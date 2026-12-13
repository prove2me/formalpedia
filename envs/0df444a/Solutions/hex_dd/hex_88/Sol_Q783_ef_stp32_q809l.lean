-- Prove2me | solution 1 for Q783.ef_stp32_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:43.883957+00:00
-- url     : https://prove2.me/submissions/f151ec23-5148-4000-8810-385dd74b63f5

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
-- module Solutions.Q809L.Q783.ChWrapSteps
/-!
# q783: instruction steps on explicit states `st (X b) R V M pc ps` against a stop `Fk`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Fk X : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Execution of memory instructions on explicit states -/

theorem ef_stp32_q809l_oai (s s' : State) (r1 r2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none))
    (hw1 : s.mem.canWrite ea 4 = true) (hw2 : s.mem.canWrite (ea + 4#64) 4 = true) :
    instEffects s s' (.stp .W32 r1 r2 addr) = [.memWrite ea 4, .memWrite (ea + 4#64) 4] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    hal, hea, pairMemWidth, MemWidth.bytes, hw1, hw2, Bool.not_true, Bool.false_eq_true,
    if_false, Bool.and_self]

end Q783
end

theorem solution : type_of% @Q783.ef_stp32_q809l_oai := @Q783.ef_stp32_q809l_oai
