-- Prove2me | solution 1 for GlobalTheory.T.integrableOn_vertical_ray_norm_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:26.435037+00:00
-- url     : https://prove2.me/submissions/f270cfb9-02ff-4c2e-848b-5f0619bd82ce

import Mathlib
import Definitions.hex_cf.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnVerticalRayNormIntegralLe
import Definitions.hex_16.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnVerticalRayNormIntegralLeStatement
import Theorems.hex_1d.hex_9a.Thm_GlobalTheory_vertRay_integral_expPow_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℂ → ℂ) (K c : ℝ) (m : ℕ) (τ : ℂ), ContinuousOn g {z : ℂ | 0 < z.im} → 0 < c →
    (∀ z : ℂ, 1 ≤ z.im → ‖g z‖ ≤ K * Real.exp (-c * z.im) * (1 + ‖z‖) ^ m) → 1 ≤ τ.im →
    IntegrableOn (fun s : ℝ => g (τ + s * Complex.I)) (Ioi 0) ∧
      ‖∫ s in Ioi (0:ℝ), g (τ + s * Complex.I)‖ ≤
        K * Real.exp (-c * τ.im) * (1 + ‖τ‖) ^ m * ∫ s in Ioi (0:ℝ), Real.exp (-c * s) * (1 + s) ^ m := by
  first | exact @GlobalTheory.vertRay_integral_expPow_bound | exact GlobalTheory.vertRay_integral_expPow_bound | (intros; apply GlobalTheory.vertRay_integral_expPow_bound <;> assumption)
end _root_.GlobalTheory.T
