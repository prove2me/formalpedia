-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.sgn_of_lt_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:14.119731+00:00
-- url     : https://prove2.me/submissions/f7ce081b-a5b7-46e4-8642-7a9dce3bd6f3

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution {i : Fin m} {T : Finset (Fin m)} (h : ∀ x ∈ T, i < x) : sgn i T = 1 := by
  unfold sgn
  rw [Finset.filter_false_of_mem (fun x hx => not_lt.2 (h x hx).le)]
  simp
end GlobalTheory.ExtFunctor
