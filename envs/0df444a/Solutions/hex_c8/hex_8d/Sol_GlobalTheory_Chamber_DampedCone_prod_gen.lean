-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.prod_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:08:14.049081+00:00
-- url     : https://prove2.me/submissions/1647823d-c7ea-400b-83bd-febc6258a24d

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution (φ : A0 k → ℂ) : ∏ i, -φ (gen P S R i) =
    ((-1) ^ (P \ S).card * ∏ u ∈ P \ S, φ (wt S u)) * ((-1) ^ (S \ R).card * ∏ u ∈ S \ R, φ (rt S u)) := by
  rw [Fintype.prod_sum_type, ← prod_neg, ← prod_neg, ← Finset.prod_coe_sort (P \ S), ← Finset.prod_coe_sort (S \ R)]
  rfl
end GlobalTheory.Chamber.DampedCone
