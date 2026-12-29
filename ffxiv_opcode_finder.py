import idaapi
import idc
import idautils
import ida_bytes
import ida_nalt
import ida_xref
import ida_search
import ida_ua
import ida_hexrays
import ida_funcs
import os
import json
import functools
import re
import typing
from ida_hexrays import *

ConfigPath = os.path.dirname(os.path.realpath(__file__))
OutputPath = os.path.join(
    os.path.dirname(os.path.realpath(__file__)),
    f"output",
)
print("Begin FFXIVnetworkFinder...")
seg_dict = {
    idc.get_segm_name(seg): (idc.get_segm_start(seg), idc.get_segm_end(seg))
    for seg in idautils.Segments()
}
min_ea = idaapi.inf_get_min_ea()
max_ea = idaapi.inf_get_max_ea()
min_text_ea = seg_dict[".text"][0]
max_text_ea = seg_dict[".text"][1]

slist = idautils.Strings()
slist_s = [str(s) for s in slist]  # s.ea, s.length, s.type, str(s)
for s in slist_s:
    if r"/*****ff14******rev" in s:
        _splited = s.split("_")
        BuildID = _splited[1].replace("/", ".")
        VersionID = int(_splited[0][_splited[0].index("rev") + 3:])
        break
for s in slist_s:
    if r"ffxiv_dx11.pdb" in s:
        if "GenCh" in s: # Why?
            Region_s = "shanda"
            version_s = s.split('\\')[4].split('_')[1]
            break

        Region_s,version_s = s.split('\\')[4].split('_')
        break
if Region_s == 'shanda':
    Region = 'CN'
elif Region_s == 'ver':
    Region = 'Global'
elif Region_s == 'actoz':
    Region = 'KR'
else:
    Region='Unknown'
print(f"{Region} {version_s} {VersionID:08X} {BuildID}")

errors = {
    "SigNotFound": [],
    "IndexFailed": [],
    "FuncNotFound": [],
    "ArgvNotFound": [],
    "DoubleCase": {},
    "DoubleXref": {},
    "DoublePath": {},
}
#########
# Utils #
#########
JMP_INS = ["jmp", "ja", "jz", "jnz", "je", "jne", "jg", "jge", "jl", "jle"]
CALL_INS = ["call"]
RET_INS = ["ret", "retn"]
CTRL_INS = JMP_INS + CALL_INS + RET_INS


def get_ctrl_target(ea):
    xrefs = list(idautils.XrefsFrom(ea, flags=1))
    return xrefs[0].to if len(xrefs) > 0 else idc.BADADDR


def find_pattern(pattern, times=1):
    address = min_text_ea
    while times>0:
        address = ida_bytes.find_bytes(pattern, range_start=idc.next_head(address), range_end=max_text_ea)
        times-=1
        if address == idc.BADADDR:
            return idc.BADADDR
    return address


def find_next_insn(ea, insn, step=30):
    for _ in range(step):
        if idc.print_insn_mnem(ea) == insn:
            return ea
        if ea >= max_ea:
            break
        ea = idc.next_head(ea)
    return idc.BADADDR


def find_prev_insn(ea, insn, step=10):
    for _ in range(step):
        if idc.print_insn_mnem(ea) == insn:
            return ea
        if ea <= min_ea:
            break
        ea = idc.prev_head(ea)
    return idc.BADADDR


def find_prev_ctrl(cea, up):
    while cea > up:
        if idc.print_insn_mnem(cea) in CTRL_INS:
            return cea
        cea = idc.prev_head(cea)
    return up


def find_next_ctrl(cea, down):
    while cea < down:
        if idc.print_insn_mnem(cea) in CTRL_INS:
            return cea
        cea = idc.next_head(cea)
    return down

# 感谢头子 :))))
def find_event_packets(func_ea, sender):
    class OperandLine(typing.NamedTuple):
        ea: int
        insn: str
        op1: int
        op2: int
        val1: int
        val2: int

        a = property(lambda self: (self.op1, self.val1))
        b = property(lambda self: (self.op2, self.val2))

    get_op = lambda ea: OperandLine(
        ea,
        idc.print_insn_mnem(ea),
        idc.get_operand_type(ea, 0),
        idc.get_operand_type(ea, 1),
        idc.get_operand_value(ea, 0),
        idc.get_operand_value(ea, 1)
    )

    func = ida_funcs.get_func(func_ea)

    def find_set(ea, o, v):
        analyzed = set()
        to_analyze = [ea]

        while to_analyze:
            analyzed.add(cur := to_analyze.pop())

            op = get_op(cur)

            if op.op1 == o and op.val1 == v:
                if op.insn == "lea":
                    if op.op2 == idaapi.o_displ:
                        yield from find_set(cur, idaapi.o_displ, op.val2)
                        continue
                    else:
                        raise ValueError(f"Unexpected instruction at {hex(cur)}")
                elif op.insn == "mov":
                    if op.op2 == idaapi.o_imm:
                        yield cur, op.val2
                        continue
                    else:
                        raise ValueError(f"Unexpected instruction at {hex(cur)}")

            for xref in idautils.XrefsTo(cur):
                if xref.type in (ida_xref.fl_JN, ida_xref.fl_JF, ida_xref.fl_F) and func.contains(xref.frm) and xref.frm not in analyzed:
                    to_analyze.append(xref.frm)

    set_vals = {}

    class CV(ctree_visitor_t):
        def visit_expr(self, expr: cexpr_t) -> int:
            if expr.op == cot_call and idc.get_operand_value(expr.ea, 0) == sender:
                for ea, v in find_set(expr.ea, idaapi.o_reg, 2):
                    assert ea not in set_vals
                    set_vals[ea] = v
            return 0

    CV(CV_FAST).apply_to(ida_hexrays.decompile(func.start_ea).body, None)

    def find_cond(start_ea, end_eas):
        analyzed = set()
        to_analyze = [(start_ea, [], None)]

        while to_analyze:
            cur, conds, last_cond = to_analyze.pop()
            analyzed.add(cur)
            if cur in end_eas:
                yield cur, conds
                continue
            op = get_op(cur)
            xrefs = [xref for xref in idautils.XrefsFrom(cur) if xref.type in (ida_xref.fl_JN, ida_xref.fl_JF, ida_xref.fl_F) and func.contains(xref.to)]
            if len(xrefs) == 2:
                for xref in xrefs:
                    to_analyze.append((xref.to, conds + [(cur, op.insn, last_cond, xref.type == ida_xref.fl_F)], last_cond))
            elif len(xrefs) <= 1:
                if op.insn in ("test", "cmp"): last_cond = op
                to_analyze.extend((xref.to, conds, last_cond) for xref in xrefs if xref.to not in analyzed)
            else:
                raise ValueError(f"Unexpected number of xrefs at {hex(cur)}")

    for ea, conds in find_cond(func.start_ea, set_vals):
        v = set_vals[ea]
        last_op = conds[-1][2]
        if last_op.op2 != idaapi.o_imm:
            raise ValueError(f"Last condition is not an immediate value at {hex(ea)}")
        max_va = 255
        min_val = 0
        for ea_, insn, op, is_def in reversed(conds):
            if op.a != last_op.a: break
            if op.op2 != idaapi.o_imm: continue  # no need to handle this case
            if op.insn == "test":
                raise ValueError(f"Should not have test instruction at {hex(ea_)}")
                # if insn == "jnz":
                #     desc = "!&" if is_def else "&"
                # elif insn == "jz":
                #     desc = "&" if is_def else "!&"
                # else:
                #     raise ValueError(f"Unexpected instruction at {hex(ea_)}")
            elif op.insn == "cmp":
                if insn == "jge":
                    desc = "<" if is_def else ">="
                elif insn == "jle":
                    desc = ">" if is_def else "<="
                elif insn == "jg":
                    desc = "<=" if is_def else ">"
                elif insn == "jl":
                    desc = ">=" if is_def else "<"
                elif insn == "ja":
                    desc = "<=" if is_def else ">"
                elif insn == "jae":
                    desc = "<" if is_def else ">="
                elif insn == "jb":
                    desc = ">=" if is_def else "<"
                elif insn == "jbe":
                    desc = ">" if is_def else "<="
                elif insn == "je":
                    desc = "!=" if is_def else "=="
                elif insn == "jne":
                    desc = "==" if is_def else "!="
                else:
                    raise ValueError(f"Unexpected instruction at {hex(ea_)}")
            else:
                raise ValueError(f"Unexpected instruction at {hex(ea_)}")
            match desc:
                case "<":
                    max_va = min(max_va, op.val2 - 1)
                case ">":
                    min_val = max(min_val, op.val2 + 1)
                case "<=":
                    max_va = min(max_va, op.val2)
                case ">=":
                    min_val = max(min_val, op.val2)
                case "==":
                    max_va = min(max_va, op.val2)
                    min_val = max(min_val, op.val2)
                    break
        yield v, min_val, max_va, conds


#'ZoneClientIpc'
#'ChatServerIpc'
#'ChatClientIpc'
#'LobbyServerIpc'
#'LobbyClientIpc'

#####################
# ServerZoneIpcType #
#####################
class SwitchTable:
    def __init__(self, ea) -> None:
        self.content = []
        self.switch_func = ida_funcs.get_func(ea)

        # 查找函数中所有可能的跳转指令
        potential_switches = []
        current_addr = self.switch_func.start_ea
        while current_addr < self.switch_func.end_ea:
            if idc.print_insn_mnem(current_addr).lower() == "jmp":
                switch_info = ida_nalt.get_switch_info(current_addr)
                if switch_info and switch_info.ncases > 0:
                    potential_switches.append((current_addr, switch_info))
            current_addr = idc.next_head(current_addr, self.switch_func.end_ea)

        # 如果没有找到任何跳转表, 尝试直接在给定地址处查找
        if not potential_switches:
            self.switch_address = find_next_insn(ea, "jmp")
            switch_info = ida_nalt.get_switch_info(self.switch_address)
            if switch_info and switch_info.ncases > 0:
                potential_switches.append((self.switch_address, switch_info))

        # 如果仍然没有找到跳转表, 则退出
        if not potential_switches:
            print(f"No valid switch table found for function at {ea:x}")
            return

        # 选择元素数量最多的跳转表
        self.switch_address, switch_info = max(potential_switches, key=lambda x: x[1].ncases)

        print(f"Selected switch table at {self.switch_address:x} with {switch_info.ncases} cases")
        print(switch_info)
        print(f"Number of cases: {switch_info.ncases}")
        print(f"Jumps address: {switch_info.jumps:x}")

        # Use calc_switch_cases to correctly handle compressed jump tables
        results = ida_xref.calc_switch_cases(self.switch_address, switch_info)

        # Build a map from target address to case values
        target_to_cases = {}
        for idx in range(len(results.cases)):
            target = results.targets[idx]
            cases = results.cases[idx]
            if target not in target_to_cases:
                target_to_cases[target] = []
            for case_val in cases:
                target_to_cases[target].append(case_val)

        # Process each unique target
        for target, case_list in target_to_cases.items():
            startea = target
            endea = min(
                find_next_insn(startea, "jmp", 1000),
                find_next_insn(startea, "retn", 1000),
            )
            # Add an entry for each case value
            for case_val in case_list:
                print(f"case 0x{case_val:03x}: jmp@{startea:x} - {endea:x}")
                self.content.append({"case": case_val, "start": startea, "end": endea})
        return

    def in_switch(self, ea) -> bool:
        return (
            True
            if ea > self.switch_func.start_ea and ea < self.switch_func.end_ea
            else False
        )

    def index(self, ea) -> list:
        maybe = []
        if self.in_switch(ea):
            maybe = [
                case["case"]
                for case in self.content
                if (ea >= case["start"] and ea <= case["end"])
            ]
        return maybe


class SimpleSwitch:
    def __init__(self, switch_address):
        self.content = []
        self.switch_func = ida_funcs.get_func(switch_address)
        if not self.switch_func:
            print(f"Error: Could not find function at 0x{switch_address:x}")
            return
        
        self.switch_func_item = list(idautils.FuncItems(self.switch_func.start_ea))

        if self._is_old_sub_chain_pattern():
            print("Detected old 'sub-chain' pattern. Using legacy parser.")
            self.process_case_block(self.switch_func.start_ea, 0, 0, False, '')
        else:
            print("Detected new 'cmp-jmp' pattern. Using modern parser.")
            self._process_new_cmp_jmp_pattern()
        
        print("--- Extraction Complete ---")
        if not self.content:
            print("Warning: No case-arg pairs were extracted. The code pattern might have changed again.")
            raise ValueError("SimpleSwitch failed to extract any case-arg pairs")
        else:
            final_content = []
            seen_args = set()
            for item in sorted(self.content, key=lambda x: x['case']):
                if item['arg'] not in seen_args:
                    final_content.append(item)
                    seen_args.add(item['arg'])

            self.content = final_content
            for item in self.content:
                print(f"Case: 0x{item['case']:04X} -> Arg: {item['arg']} (0x{item['arg']:X})")
            print(f"Total items found: {len(self.content)}")

    def _is_old_sub_chain_pattern(self):
        for ea in self.switch_func_item:
            if idc.print_insn_mnem(ea) == "sub" and "r10d" in idc.print_operand(ea, 0):
                 return True
        return False

    # Old 'sub-chain' pattern
    def process_case_block(self, start, rcase, ccase, iscmp, reg):
        _reg = reg
        _reg_case = rcase
        _t_mov_op1 = 0
        _t_cmp_tmp = ccase
        _t_cmp_yes = iscmp
        for ea in self.switch_func_item:
            if ea < start: continue
            if not self.switch_func.contains(ea): continue
            ins = idc.print_insn_mnem(ea)
            op0 = idc.print_operand(ea, 0)
            op1 = idc.print_operand(ea, 1)
            if ins in JMP_INS:
                target_ea = get_ctrl_target(ea)
                if target_ea > ea: self.process_case_block(target_ea, _reg_case, _t_cmp_tmp, _t_cmp_yes, _reg)
                continue
            if ins in RET_INS: continue
            if ins == "mov":
                if idc.get_operand_type(ea, 1) == idaapi.o_imm: _t_mov_op1 = idc.get_operand_value(ea, 1)
                continue
            if ins == "movzx" and op1 == 'r8w':
                _reg = op0
                continue
            if ins == "call":
                _case = _t_cmp_tmp if _t_cmp_yes else _reg_case
                if self.index(_t_mov_op1) or _t_mov_op1 == 0: continue
                self.content.append({"case": _case, "arg": _t_mov_op1})
                continue
            if ins == "cmp" and op0 == _reg:
                if idc.get_operand_type(ea, 1) == idaapi.o_imm:
                    val = idc.get_operand_value(ea, 1)
                    if idc.print_insn_mnem(idc.next_head(ea)) == 'jnz':
                        _reg_case += val
                        _t_cmp_yes = False
                    else:
                        _t_cmp_tmp = val
                        _t_cmp_yes = True
                continue
            if ins == "sub" and op0 == _reg:
                if idc.get_operand_type(ea, 1) == idaapi.o_imm:
                    _reg_case += idc.get_operand_value(ea, 1)
                    _t_cmp_yes = False
                continue

    # New 'cmp-jmp' pattern
    def _process_new_cmp_jmp_pattern(self):
        processed_handlers = set()

        for ea in self.switch_func_item:
            if not (idc.print_insn_mnem(ea) == "cmp" and idc.print_operand(ea, 0) == 'r8w'):
                continue

            case_val = None
            if idc.get_operand_type(ea, 1) == idaapi.o_imm:
                case_val = idc.get_operand_value(ea, 1)
            else:
                case_val = self._find_case_for_cmp(ea)

            if case_val is None:
                continue

            current_ea = ea
            for _ in range(5): 
                current_ea = idc.next_head(current_ea)
                if not current_ea or not self.switch_func.contains(current_ea):
                    break

                mnem = idc.print_insn_mnem(current_ea)

                if mnem in ["jz", "je"]:
                    target_ea = get_ctrl_target(current_ea)
                    if target_ea not in processed_handlers:
                        arg_val = self._find_arg_in_block(target_ea)
                        if arg_val is not None:
                            self.content.append({"case": case_val, "arg": arg_val})
                            processed_handlers.add(target_ea)
                
                elif mnem in ["jnz", "jne"]:
                    fallthrough_ea = idc.next_head(current_ea)
                    if fallthrough_ea not in processed_handlers:
                        arg_val = self._find_arg_in_block(fallthrough_ea)
                        if arg_val is not None:
                            self.content.append({"case": case_val, "arg": arg_val})
                            processed_handlers.add(fallthrough_ea)
                
                elif not mnem.startswith('j'):
                    if current_ea not in processed_handlers:
                        arg_val = self._find_arg_in_block(current_ea)
                        if arg_val is not None:
                            self.content.append({"case": case_val, "arg": arg_val})
                            processed_handlers.add(current_ea)
                    break

    def _find_case_for_cmp(self, cmp_ea):
        if idc.get_operand_type(cmp_ea, 1) != idaapi.o_reg: return None
        cmp_op1_reg = idc.print_operand(cmp_ea, 1)
        prev_ea = cmp_ea
        for _ in range(5):
            prev_ea = idc.prev_head(prev_ea)
            if not prev_ea or prev_ea < self.switch_func.start_ea: break
            mov_op0_reg = idc.print_operand(prev_ea, 0)
            if idc.print_insn_mnem(prev_ea) == "mov" and cmp_op1_reg in mov_op0_reg:
                if idc.get_operand_type(prev_ea, 1) == idaapi.o_imm:
                    return idc.get_operand_value(prev_ea, 1)
        return None

    def _find_arg_in_block(self, block_start_ea):
        current_ea = block_start_ea
        for _ in range(15):
            if not self.switch_func.contains(current_ea): break
            insn_mnem = idc.print_insn_mnem(current_ea)
            if insn_mnem == "mov" and idc.get_operand_type(current_ea, 0) == idaapi.o_displ:
                if idc.get_operand_type(current_ea, 1) == idaapi.o_imm:
                    return idc.get_operand_value(current_ea, 1)
            if insn_mnem.startswith('j') or insn_mnem.startswith('ret'):
                break
            current_ea = idc.next_head(current_ea)
        return None

    def index(self, arg):
        for item in self.content:
            if item["arg"] == arg:
                return item["case"]
        return None
    
class SimpleSwitch2:
    def __init__(self, switch_address) -> None:
        self.content = []
        self.switch_func = ida_funcs.get_func(switch_address)
        self.switch_func_item = list(idautils.FuncItems(switch_address))
        self.process_case_block(self.switch_func.start_ea)
        print(self.content)
        if (self.content == []):
            raise ValueError("SimpleSwitch2 failed to extract any case-arg pairs")

    def process_case_block(self, start):
        _current_case = None
        _jump_targets = {}

        for ea in self.switch_func_item:
            if ea < start:
                continue
            ins = idc.print_insn_mnem(ea)
            op0 = idc.print_operand(ea, 0)
            op1 = idc.print_operand(ea, 1)

            if ins == "cmp" and op0 == "r8w":
                if op1.endswith('h'):
                    case_val = int(op1.strip('h'), 16)
                elif op1 == "ax":
                    prev_ea = idc.prev_head(ea)
                    prev_ins = idc.print_insn_mnem(prev_ea)
                    prev_op0 = idc.print_operand(prev_ea, 0)
                    prev_op1 = idc.print_operand(prev_ea, 1)
                    if prev_ins == "mov" and prev_op0 == "eax" and prev_op1.endswith('h'):
                        case_val = int(prev_op1.strip('h'), 16)
                    else:
                        continue
                else:
                    try:
                        case_val = int(op1, 16) if op1.isdigit() else None
                    except:
                        continue
                    
                if case_val is not None:
                    next_ea = idc.next_head(ea)
                    next_ins = idc.print_insn_mnem(next_ea)
                    if next_ins in ["jz", "je"]:
                        target = idc.get_operand_value(next_ea, 0)
                        _jump_targets[target] = case_val
                    elif next_ins in ["jnz", "jne"]:
                        _current_case = case_val
                        
        for target_ea, case_val in _jump_targets.items():
            self.process_target(target_ea, case_val)
            
        if _current_case is not None:
            for ea in self.switch_func_item:
                ins = idc.print_insn_mnem(ea)
                op0 = idc.print_operand(ea, 0)
                op1 = idc.print_operand(ea, 1)
                
                if ins == "mov" and op0.startswith("[rsp") and op1.endswith('h'):
                    arg_val = int(op1.strip('h'), 16)
                    if self.index(arg_val) is None:
                        self.content.append({"case": _current_case, "arg": arg_val})
                        print(f"case:0x{_current_case:03x} arg@{arg_val:x}")
                    break

    def process_target(self, target_ea, case_val):
        for ea in self.switch_func_item:
            if ea < target_ea:
                continue
                
            ins = idc.print_insn_mnem(ea)
            op0 = idc.print_operand(ea, 0)
            op1 = idc.print_operand(ea, 1)
            
            if ins == "mov" and op0.startswith("[rsp") and op1.endswith('h'):
                arg_val = int(op1.strip('h'), 16)
                if self.index(arg_val) is None:
                    self.content.append({"case": case_val, "arg": arg_val})
                    print(f"case:0x{case_val:03x} arg@{arg_val:x}")
                break
                
            if ins == "retn" or (ins == "jmp" and ea != target_ea):
                break

    def index(self, arg):
        for case in self.content:
            if case["arg"] == arg:
                return case["case"]
        return None

def map_switch_jumps(_si: int):
    si = ida_nalt.switch_info_t()
    res = {}
    if ida_nalt.get_switch_info(si, _si):
        results = ida_xref.calc_switch_cases(_si, si)
        for idx in range(len(results.cases)):
            s = res.setdefault(results.targets[idx], set())
            for _idx in range(len(cases := results.cases[idx])):
                s.add(cases[_idx])
    return res

class SwitchTableX:
    def __init__(self, ea) -> None:
        self.content = []
        self.switch_func = ida_funcs.get_func(ea)
        self.switch_address = find_next_insn(ea, "jmp")
        print(f"switch table at {self.switch_address:x} <- {ea:x}")
        switch_info = ida_nalt.get_switch_info(self.switch_address)

        if not switch_info:
            print(f"Error: No switch info found at {self.switch_address:x}")
            return

        print(f"ncases: {switch_info.ncases}")
        print(f"jumps: {switch_info.jumps:x}")

        # Use calc_switch_cases to correctly handle compressed jump tables
        results = ida_xref.calc_switch_cases(self.switch_address, switch_info)

        # Build a map from target address to case values
        target_to_cases = {}
        for idx in range(len(results.cases)):
            target = results.targets[idx]
            cases = results.cases[idx]
            if target not in target_to_cases:
                target_to_cases[target] = []
            for case_val in cases:
                target_to_cases[target].append(case_val)

        # Process each unique target
        for target, case_list in target_to_cases.items():
            startea = target
            endea = min(
                find_next_insn(startea, "jmp", 1000),
                find_next_insn(startea, "retn", 1000),
            )

            # Find mov instruction with immediate value
            arg_val = None
            movea = startea
            for _ in range(10):
                if idc.print_insn_mnem(movea) == "mov":
                    op0 = idc.print_operand(movea, 0)
                    # Look for mov [rsp+xx], imm
                    if "[rsp" in op0 and idc.get_operand_type(movea, 1) == idaapi.o_imm:
                        arg_val = idc.get_operand_value(movea, 1)
                        break
                if idc.print_insn_mnem(movea) in ["retn", "jmp"]:
                    break
                movea = idc.next_head(movea)

            if arg_val is None:
                arg_val = 0xffff

            # Add an entry for each case value
            for caseid in case_list:
                print(f"case:0x{caseid:x} arg:0x{arg_val:x}")
                self.content.append({"case": caseid, "arg": arg_val})

    def index(self, arg):
        for case in self.content:
            if case["arg"] == arg:
                return case["case"]
        return None

class CallTable:
    def __init__(self, func_address) -> None:
        self.content = []
        self.call_fanc = ida_funcs.get_func(func_address)
        self.init_send_table(func_address)
        self.content.sort(key=lambda x: x["case"])
        print("Sorted CallTable")
        for i in self.content:
            print(f"Code 0x{i['case']:03x}: between@{i['start']:x} - {i['end']:x}")

    def init_send_table(self, ea):
        call_ea = ea
        func = ida_funcs.get_func(ea)
        if not func:
            xrefs = [xref.frm for xref in idautils.XrefsTo(ea, 0) if xref.iscode == 1]
            for xref in xrefs:
                self.init_send_table(xref)
            return
        op_var = ""
        # find lea rdx [opcode] between func.start-call
        ea = call_ea
        while ea > func.start_ea:
            if (
                idc.print_insn_mnem(ea) == "lea"
                and idc.print_operand(ea, 0) == "rdx"
                and idc.get_operand_type(ea, 1) == idaapi.o_displ
            ):
                op_var = idc.print_operand(ea, 1)
                break
            ea = idc.prev_head(ea)
        if op_var != "":
            # find mov [opcode] imm between func.start-call
            ea = call_ea
            while ea > func.start_ea:
                if (
                    idc.print_insn_mnem(ea) == "mov"
                    and idc.print_operand(ea, 0) == op_var
                    and idc.get_operand_type(ea, 1) == idaapi.o_imm
                ):

                    op = idc.print_operand(ea, 1)
                    op = op.replace("h", "")
                    if op == "":
                        return
                    op = int(op, 16)
                    self.add_send_opcode(
                        op,
                        find_prev_ctrl(ea, func.start_ea),
                        find_next_ctrl(ea, func.end_ea),
                    )
                    break
                ea = idc.prev_head(ea)
            return
        else:
            for xref in idautils.XrefsTo(func.start_ea, 0):
                if xref.iscode == 1:
                    self.init_send_table(xref.frm)
            return

    def add_send_opcode(self, op, start, end):
        # print(f"Code 0x{op:03x}: between@{start:x} - {end:x}")
        self.content.append({"case": op, "start": start, "end": end})

    def index(self, ea):
        maybe = [i["case"] for i in self.content if ea >= i["start"] and ea < i["end"]]
        # A call signature can point to the entry of a dedicated packet sender.
        if not maybe:
            func = ida_funcs.get_func(ea)
            if func and ea == func.start_ea:
                senders = {i["case"] for i in self.content if func.start_ea <= i["start"] < func.end_ea}
                if len(senders) == 1:
                    return list(senders)
        return list(set(maybe))


class ServerZoneIpcType:
    def __init__(self, config) -> None:
        self.config = config.content["ServerZoneIpcType"]

        self.content = {}
        self.table = SwitchTable(self.config["__init__"]["ProcessZonePacketDown"])
        del self.config["__init__"]["ProcessZonePacketDown"]
        self.find_virtual_packets(self.config["__init__"])
        self.funcs = {}
        for func in self.config["__init__"]:
            if self.config["__init__"][func]:
                try:
                    print(f"Init SimpleSwitch {func}")
                    self.funcs[func] = SimpleSwitch(self.config["__init__"][func])
                except:
                    try:
                        print(f"Init SimpleSwitch2 {func}")
                        self.funcs[func] = SimpleSwitch2(self.config["__init__"][func])
                    except:
                        print(f"Init SwitchTableX {func}")
                        self.funcs[func] = SwitchTableX(self.config["__init__"][func])
        del self.config["__init__"]
        print("ServerZone Inited...")
        for name in self.config:
            if type(self.config[name]) == int:
                self.find_in_table(self.config[name], name)
            elif type(self.config[name]) == dict:
                if "Param" in self.config[name]:
                    func = self.config[name]["Function"]
                    argv = self.config[name]["Param"]
                    self.find_in_simple(func, argv, name)

    def find_virtual_packets(self, init):
        # The zone switch merges capacities. The second dispatcher keeps a vtable slot per packet.
        dispatch = init.pop("ZoneDownVirtualDispatch")
        virtual_cases = {
            name: init.pop(name + "Case")
            for name in ("HousingZoneInfo", "PingSyncReply", "CrossRealmListings", "CrossRealmListingsOverview")
        }
        groups = [
            (init.pop("EventResumeCase"), tuple(range(8)), tuple(f"EventResume{n}" for n in (2, 4, 8, 16, 32, 64, 128, 255))),
            (init.pop("EventResumeNumStrCase"), (0, 2), ("EventResume2Str", "EventResume4Str")),
        ]
        # Four consecutive case bodies forward the whole packet to inventory batch handlers.
        # Names within each group follow vtable order, independent of opcode numbering.
        # The last item variant shares the dispatcher but has no confirmed name.
        batch = init.pop("InventoryBatchCase")
        if batch:
            for indices, names in (
                ((0, 1, 4, 8), ("UpdateItem", "ContainerInfo", "CurrencyCrystalInfo", None)),
                ((0, 1), ("InventoryTransactionFinish", "InventoryTransaction")),
                ((0, 1), ("RetainerMarketPriceEnd", "RetainerMarketPrice")),
                ((0, 1), ("RetainerInfoEnd", "RetainerInfo")),
            ):
                groups.append((batch, indices, names))
                batch = idc.next_head(find_next_insn(batch, "jmp"))
        if not dispatch:
            return
        jump = find_next_insn(dispatch, "jmp")
        info = ida_nalt.get_switch_info(jump)
        if not info:
            errors["IndexFailed"].append("ZoneDownVirtualDispatch")
            return
        cases = ida_xref.calc_switch_cases(jump, info)
        targets = {op: cases.targets[i] for i, values in enumerate(cases.cases) for op in values}
        for case_ea, indices, names in groups:
            if not case_ea:
                continue
            group = {entry["case"] for entry in self.table.content if entry["start"] == case_ea}
            slots = {}
            for opcode in group.intersection(targets):
                tail = find_next_insn(targets[opcode], "jmp", 4)
                if tail != idc.BADADDR and idc.get_operand_type(tail, 0) == idaapi.o_displ:
                    slots[idc.get_operand_value(tail, 0)] = opcode
            offsets = sorted(slots)
            if len(group) != len(names) or len(offsets) != len(names) or any(
                offset - offsets[0] != index * 8 for index, offset in zip(indices, offsets)
            ):
                errors["IndexFailed"].extend(name for name in names if name)
                continue
            for name, offset in zip(names, offsets):
                if name:
                    self.content[name] = slots[offset]
                    print(f"Opcode 0x{slots[offset]:03x}: {name} (vtable+0x{offset:x})")

        for name, case_ea in virtual_cases.items():
            if not case_ea:
                continue
            matches = [op for op, target in targets.items() if target == case_ea]
            if len(matches) == 1:
                self.content[name] = matches[0]
                print(f"Opcode 0x{matches[0]:03x}: {name} (virtual case@{case_ea:x})")
            else:
                errors["IndexFailed"].append(name)

    def find_in_simple(self, func, argv, name):
        if func not in self.funcs:
            errors["FuncNotFound"].append(name)
            return False
        op = self.funcs[func].index(argv)
        if not op:
            print(f"func {func} - {name} {argv} \n{self.funcs[func].content}")
            errors["ArgvNotFound"].append(name)
            return False
        self.content[name] = op
        print(f'Opcode 0x{op:03x}({op:03d}): {name}')
        return True

    def find_in_table_result(self, ea, name):
        maybe = self.table.index(ea)
        if len(maybe) > 0:
            if len(maybe) > 1:
                print(f"{name} Double Case")
                if name not in errors["DoubleCase"]:
                    errors["DoubleCase"][name] = maybe
            for op in maybe:
                print(
                    f'Opcode 0x{op:03x}({op:03d}): {name} {"?(Double Case)"if(len(maybe)>1)else "?(Double Xref)"if(name in self.content)else""}'
                )
                if name not in self.content:
                    self.content[name] = op
                else:
                    if name not in errors["DoubleXref"]:
                        errors["DoubleXref"][name] = [self.content[name]] + maybe
                    else:
                        errors["DoubleXref"][name] += maybe
            return True
        else:
            return False

#todo 递归层数检查
    def find_in_table_process(self, ea, name):
        print(f'{name} 0x{ea:03x}')
        if idaapi.segtype(ea) != idaapi.SEG_CODE:
            return False
        func = ida_funcs.get_func(ea)
        if func:
            ea = func.start_ea
        xrefs_all = list(idautils.XrefsTo(ea, flags=1))
        if len(xrefs_all) <= 0:
            return False
        xrefs = [xref.frm for xref in xrefs_all if self.table.in_switch(xref.frm)]
        if len(xrefs) < 1:
            if functools.reduce(
                lambda a, b: a or b,
                [self.find_in_table_process(xref.frm, name) for xref in xrefs_all],
            ):
                return True
            else:
                return False
        else:
            ea = xrefs[0]
            return self.find_in_table_result(ea, name)

    def find_in_table(self, ea, name):
        if self.find_in_table_result(ea, name):
            return True
        if self.find_in_table_process(ea, name):
            return True
        print(f"{name} NotFound")
        errors["IndexFailed"].append(name)
        return False


def find_action_effect_decode_branches(func_ea):
    """Find effect packet opcodes from their field transforms in the decode switch."""
    func = ida_funcs.get_func(func_ea)
    decoded = {}
    cfunc = ida_hexrays.decompile(func.start_ea)

    class Visitor(ctree_visitor_t):
        def __init__(self):
            super().__init__(CV_FAST)

        def visit_insn(self, ins):
            if ins.op != cit_switch:
                return 0

            for case in ins.cswitch.cases:
                values = list(case.values)
                if len(values) != 1:
                    continue

                body = "\n".join(item.dstr() for item in case.cblock)
                name = None

                action_id = re.search(r"LODWORD\((\w+)\[3\]\) -= v16", body)
                if action_id and f"&{action_id.group(1)}[10]" in body:
                    loop = re.search(r"for \(\s*\w+ = 0;\s*\w+ < (2|4);", body)
                    if loop:
                        target_count = int(loop.group(1))
                        name = f"ActionEffect{target_count}"
                        action_id_offset, effect_offset = 24, 64
                else:
                    action_id = re.search(r"HIDWORD\((\w+)\[3\]\) -= v16", body)
                    if action_id:
                        base = re.escape(action_id.group(1))
                        if re.search(rf"\(char \*\)&{base}\[10\] \+ 2", body) and re.search(r"for \(\s*\w+ = 0;\s*\w+ == 0;", body):
                            name, target_count, action_id_offset, effect_offset = "UnknownEffect01", 1, 28, 66
                        elif re.search(rf"\(char \*\)&{base}\[9\] \+ 2", body) and re.search(r"for \(\s*\w+ = 0;\s*\w+ < 0x10;", body):
                            name, target_count, action_id_offset, effect_offset = "UnknownEffect16", 16, 28, 58

                if name:
                    decoded[name] = {
                        "opcode": values[0],
                        "switch_address": ins.ea,
                        "case_address": case.ea,
                        "action_id_offset": action_id_offset,
                        "effect_offset": effect_offset,
                        "target_count": target_count,
                    }
            return 0

    Visitor().apply_to(cfunc.body, None)
    return decoded


class ClientZoneIpcType:
    def __init__(self, config) -> None:
        self.config = config.content["ClientZoneIpcType"]
        self.content = {}

        # ProcessZonePacketUp 是最底层的发送函数
        base_sender_ea = self.config["__init__"]["ProcessZonePacketUp"]
        self.table = CallTable(base_sender_ea)

        # 查找 wrapper 函数（调用 ProcessZonePacketUp 的函数）
        wrapper_funcs = self.find_wrapper_functions(base_sender_ea)
        print(f"Found {len(wrapper_funcs)} potential wrapper functions")

        # 初始化事件包查找器字典
        self.event_funcs = {}
        for func_name in list(self.config.get("__init__", {}).keys()):
            if func_name == "ProcessZonePacketUp":
                continue  # 跳过基础发送函数本身

            func_ea = self.config["__init__"][func_name]
            if func_ea:
                try:
                    # 尝试为该函数找到合适的 sender（wrapper）
                    sender_ea = self.find_best_sender(func_ea, wrapper_funcs)
                    if sender_ea != idc.BADADDR:
                        # 将生成器转换为列表
                        self.event_funcs[func_name] = list(find_event_packets(func_ea, sender_ea))
                        print(f"Initialized event packet finder for {func_name} with sender@{sender_ea:x}: found {len(self.event_funcs[func_name])} entries")
                    else:
                        print(f"Could not find suitable sender for {func_name}")
                except Exception as e:
                    print(f"Failed to initialize event packet finder for {func_name}: {e}")

        if "__init__" in self.config:
            del self.config["__init__"]

        print("ClientZone Inited...")
        for name in self.config:
            config_value = self.config[name]
            if isinstance(config_value, dict):
                if "Pattern" in config_value and "ReadOffset" in config_value:
                    self.read_bytes_at_offset(config_value["Pattern"], config_value["ReadOffset"], name)
                elif "Function" in config_value and "Param" in config_value:
                    func = config_value["Function"]
                    param = config_value["Param"]
                    self.find_in_event_packets(func, param, name)
            elif type(config_value) == int:
                self.find_in_table(config_value, name)
            else:
                print(f"Invalid type in ClientZoneIpc -> {name}")

    def find_wrapper_functions(self, base_sender_ea):
        """查找所有调用 ProcessZonePacketUp 的 wrapper 函数（递归查找多层）"""
        wrappers = []

        def find_callers_recursive(ea, depth=0, max_depth=3):
            """递归查找调用链，最多3层"""
            if depth > max_depth:
                return

            for xref in idautils.XrefsTo(ea):
                if xref.type in (ida_xref.fl_CN, ida_xref.fl_CF):  # Call xrefs
                    caller_func = ida_funcs.get_func(xref.frm)
                    if caller_func and caller_func.start_ea not in wrappers:
                        wrappers.append(caller_func.start_ea)
                        print(f"Found wrapper function at {caller_func.start_ea:x} (depth={depth})")
                        # 继续向上查找
                        find_callers_recursive(caller_func.start_ea, depth + 1, max_depth)

        find_callers_recursive(base_sender_ea)
        return wrappers

    def find_best_sender(self, func_ea, wrapper_funcs):
        """为目标函数找到最合适的 sender（wrapper）函数"""
        func = ida_funcs.get_func(func_ea)
        if not func:
            return idc.BADADDR

        # 收集目标函数调用的所有函数
        called_funcs = set()
        for item_ea in idautils.FuncItems(func.start_ea):
            if idc.print_insn_mnem(item_ea) == "call":
                target = get_ctrl_target(item_ea)
                if target != idc.BADADDR:
                    called_funcs.add(target)

        # 查找目标函数直接调用的 wrapper
        for wrapper_ea in wrapper_funcs:
            if wrapper_ea in called_funcs:
                print(f"Found direct wrapper call: {wrapper_ea:x} for function {func_ea:x}")
                return wrapper_ea

        # 如果没有直接调用，尝试查找间接调用（通过一层）
        for called_ea in called_funcs:
            called_func = ida_funcs.get_func(called_ea)
            if called_func:
                for item_ea in idautils.FuncItems(called_func.start_ea):
                    if idc.print_insn_mnem(item_ea) == "call":
                        target = get_ctrl_target(item_ea)
                        if target in wrapper_funcs:
                            print(f"Found indirect wrapper call: {target:x} (via {called_ea:x}) for function {func_ea:x}")
                            return target

        print(f"No wrapper found for function {func_ea:x}")
        return idc.BADADDR

    def find_in_event_packets(self, func, param, name):
        """使用 find_event_packets 查找 opcode"""
        if func not in self.event_funcs:
            print(f"Event function {func} not found for {name}")
            errors["FuncNotFound"].append(name)
            return False

        try:
            for opcode, min_val, max_val, conds in self.event_funcs[func]:
                if min_val <= param <= max_val:
                    self.content[name] = opcode
                    print(f'Opcode 0x{opcode:03x}({opcode:03d}): {name} (range: {min_val}-{max_val})')
                    return True

            print(f"Param {param} not found in event packets for {name}")
            errors["ArgvNotFound"].append(name)
            return False
        except Exception as e:
            print(f"Error finding event packet for {name}: {e}")
            errors["ArgvNotFound"].append(name)
            return False

    def find_in_table(self, ea, name):
        maybe = self.table.index(ea)
        if len(maybe) > 0:
            if len(maybe) > 1:
                if name not in errors["DoublePath"]:
                    errors["DoublePath"][name] = maybe
            for op in maybe:
                print(
                    f'Opcode 0x{int(op):03x}({int(op):03d}): {name} {"?(Double Path)"if(len(maybe)>1)else""}'
                )
                if name not in self.content:
                    self.content[name] = op
            return True
        else:
            print(f"{name} NotFound")
            errors["IndexFailed"].append(name)
            return False
        
    def read_bytes_at_offset(self, pattern, offset, name):
        addr = find_pattern(pattern)
        
        if addr == idc.BADADDR:
            print(f"ClinetZone {name} pattern not found")
            errors["SigNotFound"].append(name)
            return False
        
        try:
            opcode = ida_bytes.get_dword(addr + offset)
            print(f'Opcode 0x{opcode:03x}({opcode:03d}): {name}')
            
            if name not in self.content:
                self.content[name] = opcode

            return True
        except Exception as e:
            print(f"Error reading memory at {addr + offset}: {e}")
            return False


class ConfigReader:
    def __init__(self) -> None:
        self.path = os.path.join(
            ConfigPath,
            f"signatures.json",
        )
        with open(self.path, "r") as f:
            self.content = json.load(f)
        self.instance(self.content["ServerZoneIpcType"])
        self.instance(self.content["ClientZoneIpcType"])

    def instance(self, item):
        for i in item:
            if i == "__init__":
                self.instance(item[i])
            item[i] = self.sig2addr(item[i], i)

    def sig2addr(self, sig, name):
        address = idc.BADADDR
        _sig = None

        if type(sig) == str:
            _sig = sig
        elif type(sig) == dict:
            if "Signature" in sig:
                if isinstance(sig["Signature"], dict):
                    if Region == "Global" and "Global" in sig["Signature"]:
                        _sig = sig["Signature"]["Global"]
                    elif Region == "CN" and "CN" in sig["Signature"]:
                        _sig = sig["Signature"]["CN"]
                    elif Region == "KR" and "KR" in sig["Signature"]:
                        _sig = sig["Signature"]["KR"]
                else:
                    _sig = sig["Signature"]

            if _sig is None:
                if Region == "Global" and "Global" in sig:
                    return self.sig2addr(sig["Global"], name)
                elif Region == "CN" and "CN" in sig:
                    return self.sig2addr(sig["CN"], name)
                elif Region == "KR" and "KR" in sig:
                    return self.sig2addr(sig["KR"], name)
            
            if _sig is None:
                return sig

        if not _sig:
            print(f"No valid signature found for {name}")
            errors["SigNotFound"].append(name)
            return None

        if "Index" in sig and int(sig["Index"]):
            address = find_pattern(_sig, sig["Index"]+1)
        else:
            address = find_pattern(_sig)

        if address == idc.BADADDR:
            print(f"Signature {name} Not Found")
            errors["SigNotFound"].append(name)
            return None
        else:
            if "Offset" in sig:
                address += sig["Offset"]
            if "Type" in sig and sig["Type"] == "Call":
                address = get_ctrl_target(address)
            return address


def find_inventory_action_base(clientzone):
    """Recover BASE_INVENTORY_ACTION from the client binary.

    The ItemOperation packet carries an `operation_type` field whose
    value is BASE + a fixed offset (Discard=+6, Move=+7, Exchange=+8,
    SplitStack=+9, CombineStack=+11, ...). Only BASE shifts every patch.

    Method (validated on CN 2026.06.18 / 7.51h2 -> 110):
      * Each ItemOperation send wrapper builds a send-descriptor with
        the opcode immediate stored at descriptor+0 and operation_type at
        descriptor+0x24.
      * The cross-container move family (Move/Exchange/CombineStack) is enqueued
        by callers that special-case container id 2006. BASE = min(move-family
        operation_type) - 7, because Move (+7) is the lowest offset of the family.
      * Sanity: {BASE+6,+7,+8,+9,+11} must all appear among the observed
        operation types; otherwise a warning is printed instead of a silent guess.
    """
    OPTYPE_DESC_OFFSET = 0x24
    MOVE_OFFSET = 7
    SPECIAL_CONTAINER = 2006
    SANITY_OFFSETS = (6, 7, 8, 9, 11)

    opcode = clientzone.content.get("ItemOperation")
    if opcode is None:
        print("BASE_INVENTORY_ACTION: ItemOperation opcode missing, skipping")
        return None

    # Inventory send-wrapper functions (reuse the already-built send CallTable).
    wrappers = set()
    for entry in clientzone.table.content:
        if entry["case"] == opcode:
            fn = ida_funcs.get_func(entry["start"])
            if fn:
                wrappers.add(fn.start_ea)

    # operation_type per wrapper = immediate stored at (opcode_store_disp + 0x24).
    optypes = {}
    for wf in wrappers:
        fn = ida_funcs.get_func(wf)
        stores = {}
        ea = fn.start_ea
        while ea < fn.end_ea and ea != idc.BADADDR:
            if (
                idc.print_insn_mnem(ea) == "mov"
                and idc.get_operand_type(ea, 0) == idaapi.o_displ
                and idc.get_operand_type(ea, 1) == idaapi.o_imm
            ):
                disp = idc.get_operand_value(ea, 0)
                if disp not in stores:
                    stores[disp] = idc.get_operand_value(ea, 1)
            ea = idc.next_head(ea)
        opdisp = None
        for disp, val in stores.items():
            if val == opcode:
                opdisp = disp
                break
        if opdisp is None:
            continue
        ot = stores.get(opdisp + OPTYPE_DESC_OFFSET)
        if ot is not None:
            optypes[wf] = ot

    if not optypes:
        print("BASE_INVENTORY_ACTION: no operation types recovered, skipping")
        return None

    # Move family = wrappers whose caller special-cases the 2006 container.
    family = []
    for wf, ot in optypes.items():
        found = False
        for xref in idautils.XrefsTo(wf, 0):
            if xref.iscode != 1:
                continue
            cf = ida_funcs.get_func(xref.frm)
            if not cf:
                continue
            ea = cf.start_ea
            while ea < cf.end_ea and ea != idc.BADADDR:
                if (
                    idc.get_operand_type(ea, 0) == idaapi.o_imm
                    and idc.get_operand_value(ea, 0) == SPECIAL_CONTAINER
                ) or (
                    idc.get_operand_type(ea, 1) == idaapi.o_imm
                    and idc.get_operand_value(ea, 1) == SPECIAL_CONTAINER
                ):
                    found = True
                    break
                ea = idc.next_head(ea)
            if found:
                break
        if found:
            family.append(ot)

    observed = set(optypes.values())
    if not family:
        print(f"BASE_INVENTORY_ACTION: move family not found; observed={sorted(observed)}")
        return None

    base = min(family) - MOVE_OFFSET
    missing = [off for off in SANITY_OFFSETS if (base + off) not in observed]
    if missing:
        print(
            f"WARNING BASE_INVENTORY_ACTION={base} failed sanity check (missing offsets "
            f"{missing}); observed={sorted(observed)}, move_family={sorted(set(family))}"
        )
    else:
        print(
            f"BASE_INVENTORY_ACTION = {base} (move family {sorted(set(family))}, "
            f"{len(optypes)} inventory ops)"
        )
    return base


_DISPATCH_JUMPS = ("jz", "je", "jnz", "jne")


def _is_dispatch_compare(ea):
    """True if this instruction's flags are consumed by an adjacent conditional branch.

    `sub` doubles as ordinary arithmetic, so it only counts as a switch case test when
    the very next instruction branches on the result. Without this guard a stray
    `sub reg, imm` in the handler body reads as a case value.
    """
    nxt = idc.next_head(ea)
    if nxt == idc.BADADDR:
        return False
    return idc.print_insn_mnem(nxt).lower() in _DISPATCH_JUMPS


def _signed32(v):
    """IDA reports immediates unsigned; a negative delta arrives as a huge value."""
    v &= 0xFFFFFFFF
    return v - 0x100000000 if v > 0x7FFFFFFF else v


def find_mail_result_consts(serverzone, clientzone):
    """Recover LetterUpdate's internal result opcodes (MAIL_*_RESULT).

    LetterUpdate (server->client) is dispatched by ProcessZonePacketDown to a
    handler that switches on the first dword of the packet body. MSVC emits
    comparisons rather than a jump table for these sparse cases, but as a
    *running subtract* chain -- each test consumes the previous remainder, so an
    immediate is a delta from the previous case, not an absolute opcode. See the
    scan loop below for the exact shape.

    We locate the handler from LetterUpdate's opcode (its case block in the
    ProcessZonePacketDown switch -> the call target), scan it for that offset-0
    cmp chain, and collect the immediates. Each internal opcode equals the client
    request opcode it answers, so we name them by matching DeleteLetter /
    SendLetter / TakeLetterAttachments.
    """
    NAME_MAP = {
        "DeleteLetter": "MAIL_DELETE_RESULT",
        "SendLetter": "MAIL_SEND_RESULT",
        "TakeLetterAttachments": "MAIL_TAKE_ATTACHMENTS_RESULT",
    }

    opcode = serverzone.content.get("LetterUpdate")
    if opcode is None:
        print("MAIL_*_RESULT: LetterUpdate opcode not found, skipping")
        return {}

    # Handler = the call target inside LetterUpdate's case block of the
    # ProcessZonePacketDown switch (serverzone.table).
    handler_ea = None
    for entry in serverzone.table.content:
        if entry["case"] != opcode:
            continue
        ea = entry["start"]
        while ea < entry["end"] and ea != idc.BADADDR:
            if idc.print_insn_mnem(ea) == "call":
                fn = ida_funcs.get_func(idc.get_operand_value(ea, 0))
                if fn:
                    handler_ea = fn.start_ea
                    break
            ea = idc.next_head(ea)
        if handler_ea is not None:
            break
    if handler_ea is None:
        print("MAIL_*_RESULT: LetterUpdate handler not found, skipping")
        return {}

    # Scan the handler for the dispatch chain on body offset 0.
    #
    # MSVC compiles these sparse cases as a *running subtract* chain, not independent
    # compares -- each test consumes the previous one's remainder:
    #
    #     mov ecx, [r15]     ; body offset 0
    #     sub ecx, 13Eh      ; jz -> case 318
    #     sub ecx, 3         ; jz -> case 321   (318 + 3)
    #     cmp ecx, 1F8h      ; jnz -> case 825  (321 + 504)
    #
    # So an immediate is a *delta from the previous case*, not an opcode. Reading them
    # literally yields one bogus value (504) and misses all three real ones. Track a
    # per-register accumulator and only trust a test whose flags feed a conditional jump.
    fn = ida_funcs.get_func(handler_ea)
    off0_regs = {}  # reg -> running accumulator, for regs traced to body offset 0
    values = []
    ea = fn.start_ea
    while ea < fn.end_ea and ea != idc.BADADDR:
        mn = idc.print_insn_mnem(ea).lower()
        t0 = idc.get_operand_type(ea, 0)
        reg = idc.get_operand_value(ea, 0) if t0 == idaapi.o_reg else None
        imm = (
            _signed32(idc.get_operand_value(ea, 1))
            if idc.get_operand_type(ea, 1) == idaapi.o_imm
            else None
        )

        if mn == "mov" and reg is not None:
            t1 = idc.get_operand_type(ea, 1)
            loaded_from_off0 = (t1 == idaapi.o_phrase) or (
                t1 == idaapi.o_displ and idc.get_operand_value(ea, 1) == 0
            )
            if loaded_from_off0:
                off0_regs[reg] = 0
            else:
                off0_regs.pop(reg, None)
        elif mn in ("sub", "add") and reg in off0_regs and imm is not None:
            delta = imm if mn == "sub" else -imm
            value = off0_regs[reg] + delta
            if _is_dispatch_compare(ea) and value not in values:
                values.append(value)
            # The register keeps the remainder either way, so the accumulator advances
            # even when this `sub` was plain arithmetic rather than a case test.
            off0_regs[reg] = value
        elif mn == "cmp" and reg in off0_regs and imm is not None:
            # `cmp` does not write the register, so the accumulator does not advance.
            value = off0_regs[reg] + imm
            if _is_dispatch_compare(ea) and value not in values:
                values.append(value)
        elif reg is not None and mn not in ("cmp", "test", "push"):
            # Any other write to a tracked register breaks the chain.
            off0_regs.pop(reg, None)
        ea = idc.next_head(ea)

    if not values:
        print("MAIL_*_RESULT: no dispatch immediates found in handler, skipping")
        return {}

    val_to_name = {}
    for cname, mname in NAME_MAP.items():
        cval = clientzone.content.get(cname)
        if cval is not None:
            val_to_name[cval] = mname

    consts = {}
    unmatched = []
    for v in values:
        name = val_to_name.get(v)
        if name:
            consts[name] = v
        else:
            unmatched.append(v)

    # Recovering nothing means the dispatch shape changed again -- say so loudly rather
    # than emitting an empty dict that reads like "this build has no mail opcodes".
    if not consts:
        print(
            f"WARNING MAIL_*_RESULT: recovered NOTHING from handler@{handler_ea:x}; "
            f"candidates={[f'{v} (0x{v:X})' for v in values]}, "
            f"expected={ {n: clientzone.content.get(n) for n in NAME_MAP} }"
        )
        return {}

    missing = [m for m in NAME_MAP.values() if m not in consts]
    if missing or unmatched:
        print(
            f"WARNING MAIL_*_RESULT partial: missing={missing}, "
            f"unmatched={[f'{v} (0x{v:X})' for v in unmatched]}"
        )
    print(f"MAIL_*_RESULT = {consts} (handler@{handler_ea:x})")
    return consts


config = ConfigReader()
print(config.content)
process_zone_packet_down = config.content["ServerZoneIpcType"]["__init__"]["ProcessZonePacketDown"]
serverzone = ServerZoneIpcType(config)
print(serverzone.content)
action_effect_decode_branches = find_action_effect_decode_branches(process_zone_packet_down)
for name in ("ActionEffect2", "ActionEffect4", "UnknownEffect01", "UnknownEffect16"):
    result = action_effect_decode_branches[name]
    serverzone.content[name] = result["opcode"]
    print(f'Opcode 0x{result["opcode"]:03x}: {name} (decode case@{result["case_address"]:x})')
clientzone = ClientZoneIpcType(config)
print(clientzone.content)
inventory_action_base = find_inventory_action_base(clientzone)
mail_result_consts = find_mail_result_consts(serverzone, clientzone)
print(errors)

extracted_consts = {}
if inventory_action_base is not None:
    extracted_consts["BASE_INVENTORY_ACTION"] = inventory_action_base
extracted_consts.update(mail_result_consts)

# Chat uses a separate dispatcher. Only include mappings captured on this build.
chat = config.content.get("ChatOpcodesByBuild", {}).get(f"{Region}_{BuildID}", {})
opcodes_internal = {
    "version": BuildID,
    "region": Region,
    "consts": extracted_consts,
    "lists": {
        "ServerZoneIpcType": serverzone.content,
        "ClientZoneIpcType": clientzone.content,
        **chat,
    },
}
opcodes = {
    **opcodes_internal,
    "lists": {
        channel: [{"name": name, "opcode": opcode} for name, opcode in entries.items()]
        for channel, entries in opcodes_internal["lists"].items()
    },
}

debugs = {
    "ClientCallTable": clientzone.table.content,
    "ActionEffectDecodeBranches": {
        name: action_effect_decode_branches[name]
        for name in ("ActionEffect2", "ActionEffect4", "UnknownEffect01", "UnknownEffect16")
    },
}


output_dir = os.path.join(
    OutputPath,
    f"{Region}_{BuildID}",
)
if not os.path.exists(output_dir):
    os.makedirs(output_dir)
outpath = lambda name: os.path.join(
    output_dir,
    name,
)
opcodes_internal_path = outpath("opcodes_internal.json")

if Region != "Global":
    ipcs_filename = f"Ipcs_{Region.lower()}.cs"
else:
    ipcs_filename = "Ipcs.cs"

opcodes_csharp_path = outpath(ipcs_filename)
errors_path = outpath("errors.json")
debugs_path = outpath("debug.json")
opcodes_path = outpath("opcodes.json")
lemegeton_path = outpath("lemegeton.xml")

with open(opcodes_path, "w+") as f:
    json.dump(opcodes, f, sort_keys=False, indent=4, separators=(",", ":"))
    print(f"Result saved on {opcodes_path}")
with open(opcodes_internal_path, "w+") as f:
    json.dump(opcodes_internal, f, sort_keys=False, indent=4, separators=(",", ":"))
    print(f"Result saved on {opcodes_internal_path}")

with open(errors_path, "w+") as f:
    json.dump(errors, f, sort_keys=False, indent=4, separators=(",", ":"))
    print(f"Error saved on {errors_path}")
with open(debugs_path, "w+") as f:
    json.dump(debugs, f, sort_keys=False, indent=4, separators=(",", ":"))
    print(f"Dump saved on {debugs_path}")

template_path = os.path.join(ConfigPath, f"machina.template")
mtemplate = []
mresult = []
with open(template_path, "r") as f:
    mtemplate = f.readlines()
for l in mtemplate:
    opcode_temp = re.match(r".+(?P<opcode_name>\{.+\})", l).groupdict()["opcode_name"]
    opcode_name = opcode_temp[1:-1]
    for op in (
        opcodes["lists"]["ServerZoneIpcType"] + opcodes["lists"]["ClientZoneIpcType"]
    ):
        if op["name"] == opcode_name:
            l = l.replace(opcode_temp, f"{op['opcode']:X}")
            break
    mresult.append(l)
with open(outpath("machina.txt"), "w+") as f:
    f.writelines(mresult)
print(f'Gen machina.txt on {outpath("machina.txt")}')


def get_enum_textblock(name, enums, ntype, indent):
    res = [f"public enum {name} : {ntype}", "{"]
    if len(enums) > 0:
        res += [f"    {k} = 0x{enums[k]:04X}," for k in enums]
    else:
        res += ['']
    res += ['};', '']
    return list(map(lambda l: " " * indent + l, res))


def get_consts_textblock(name, consts, ntype, indent):
    res = [f"public static class {name}", "{"]
    res += [f"    public const {ntype} {k} = {consts[k]};" for k in consts]
    res += ['}', '']
    return list(map(lambda l: " " * indent + l, res))


ipcs_line = [
    "// Generated by https://github.com/gamous/FFXIVNetworkOpcodes",
    f"namespace FFXIVOpcodes.{Region}",
    "{",
]
ipcs_line += get_enum_textblock("ServerLobbyIpcType", {}, 'ushort', 4)
ipcs_line += get_enum_textblock("ClientLobbyIpcType", {}, 'ushort', 4)
ipcs_line += get_enum_textblock("ServerZoneIpcType", serverzone.content, 'ushort', 4)
ipcs_line += get_enum_textblock("ClientZoneIpcType", clientzone.content, 'ushort', 4)
ipcs_line += get_enum_textblock("ServerChatIpcType", chat.get("ServerChatIpcType", {}), 'ushort', 4)
ipcs_line += get_enum_textblock("ClientChatIpcType", chat.get("ClientChatIpcType", {}), 'ushort', 4)
if extracted_consts:
    ipcs_line += get_consts_textblock("Consts", extracted_consts, 'int', 4)
ipcs_line += ["}"]
ipcs_line = list(map(lambda l: l + "\n", ipcs_line))
with open(opcodes_csharp_path, "w+") as f:
    f.writelines(ipcs_line)
print(f'Gen ipcs on {opcodes_csharp_path,}')


Region_Name="EN/DE/FR/JP" if Region=="Global" else Region

lemegeton_opcodes=f"""		<Region Name="{Region_Name}" Version="{BuildID}.0000.0000">
			<Opcodes>
				<Opcode Name="StatusEffectList" Id="{serverzone.content["StatusEffectList"]}" />
				<Opcode Name="StatusEffectList2" Id="{serverzone.content["StatusEffectList2"]}" />
				<Opcode Name="StatusEffectList3" Id="{serverzone.content["StatusEffectList3"]}" />
				<Opcode Name="Ability1" Id="{serverzone.content["ActionEffect1"]}" />
				<Opcode Name="Ability8" Id="{serverzone.content["ActionEffect8"]}" />
				<Opcode Name="Ability16" Id="{serverzone.content["ActionEffect16"]}" />
				<Opcode Name="Ability24" Id="{serverzone.content["ActionEffect24"]}" />
				<Opcode Name="Ability32" Id="{serverzone.content["ActionEffect32"]}" />
				<Opcode Name="ActorCast" Id="{serverzone.content["ActorCast"]}" />
				<Opcode Name="EffectResult" Id="{serverzone.content["EffectResult"]}" />
				<Opcode Name="ActorControl" Id="{serverzone.content["ActorControl"]}" />
				<Opcode Name="ActorControlSelf" Id="{serverzone.content["ActorControlSelf"]}" />
				<Opcode Name="ActorControlTarget" Id="{serverzone.content["ActorControlTarget"]}" />
				<Opcode Name="MapEffect" Id="{serverzone.content["MapEffect"]}" />
				<Opcode Name="EventPlay" Id="{serverzone.content["EventPlay"]}" />
				<Opcode Name="EventPlay64" Id="{serverzone.content["EventPlay64"]}" />
			</Opcodes>
		</Region>"""
with open(lemegeton_path, "w+") as f:
    f.write(lemegeton_opcodes)
print(f'Gen lemegeton_bludprint.xml on {lemegeton_path,}')
