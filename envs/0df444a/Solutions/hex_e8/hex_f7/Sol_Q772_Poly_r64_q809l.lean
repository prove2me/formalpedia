-- Prove2me | solution 1 for Q772.Poly.r64_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:01.808914+00:00
-- url     : https://prove2.me/submissions/6d1d681e-c6d5-4ff8-91c4-3a2684dbe74a

import Std.Tactic.BVDecide
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register instructions

Each is stated as a new value of one register. -/

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem r64_q809l_oai (h : (n == 31#5) = false) : (mk E V pc).readReg .W64 (.gpr n) = V.r n := by
  simp only [CpuState.readReg, CpuState.readReg64, h, Bool.false_eq_true, if_false]
  rfl

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.r64_q809l_oai := @Q772.Poly.r64_q809l_oai
