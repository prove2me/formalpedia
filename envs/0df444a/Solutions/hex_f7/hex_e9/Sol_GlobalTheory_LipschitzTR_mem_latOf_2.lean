-- Prove2me | solution 2 for GlobalTheory.LipschitzTR.mem_latOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:02.547274+00:00
-- url     : https://prove2.me/submissions/46ab6057-42d6-45f0-8bfa-e32b51241880

import Mathlib
import Definitions.hex_e8.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceDualDifferent
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RembApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField nonZeroDivisors
open GlobalTheory GlobalTheory.LipschitzTR
variable (F : Type) [Field F] [NumberField F]
variable {F}
theorem solution (N : FractionalIdeal (𝓞 F)⁰ F) (x : RSp F) :
    x ∈ latOf N ↔ ∃ a ∈ N, remb F a = x := by 
  exact Iff.rfl
