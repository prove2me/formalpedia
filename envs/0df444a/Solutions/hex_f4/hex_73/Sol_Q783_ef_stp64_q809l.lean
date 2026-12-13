-- Prove2me | solution 1 for Q783.ef_stp64_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:45.152172+00:00
-- url     : https://prove2.me/submissions/3e3f739c-ff0c-4990-81ca-815c27cafa1c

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

theorem ef_stp64_q809l_oai (s s' : State) (r1 r2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none))
    (hw1 : s.mem.canWrite ea 8 = true) (hw2 : s.mem.canWrite (ea + 8#64) 8 = true) :
    instEffects s s' (.stp .W64 r1 r2 addr) = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    hal, hea, pairMemWidth, MemWidth.bytes, hw1, hw2, Bool.not_true, Bool.false_eq_true,
    if_false, Bool.and_self]

end Q783
end

theorem solution : type_of% @Q783.ef_stp64_q809l_oai := @Q783.ef_stp64_q809l_oai
