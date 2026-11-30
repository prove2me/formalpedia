-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_const_mul_hsD_pdT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:25.889175+00:00
-- url     : https://prove2.me/submissions/a128f789-6501-46ca-b55e-5856d041735f

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_ec.hex_09.Thm_GroundTheory_Automorphic_Sobolev_hsD_add_sq
import Theorems.hex_9f.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_hsD_nonneg
import Theorems.hex_48.hex_28.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u) {c : ℝ}
    (hc : 0 ≤ c) (j k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (∑ I : Fin k → Fin n, (c * hsD j (pdT I u) x) ^ 2) = c * hsD (j + k) u x := by
  rw [sqrt_sum_sq_const_mul, abs_of_nonneg hc, ← hsD_add_sq hu, Real.sqrt_sq (hsD_nonneg _ _ _)]
end GroundTheory.Automorphic.Sobolev
