-- Prove2me | solution 1 for Ad3.LR.B.Ibp.ibp_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:52.889481+00:00
-- url     : https://prove2.me/submissions/ce57da6c-1ad4-4539-83ab-7167994000c9

import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Theorems.hex_81.hex_81.Thm_Ad3_LR_B_Ibp_ibp_iter
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.LR Ad3.LR.B
open Ad3.LR.B.Ibp
namespace Ad3.LR.B.Ibp
theorem _root_.solution (D : ℕ → (Fin 2 → ℝ) → ℂ) (χ : (Fin 2 → ℝ) → ℂ) (v : Fin 2 → ℝ) (a : ℂ)
    (hD : ∀ k, Differentiable ℝ (D k)) (hDv : ∀ k x, fderiv ℝ (D k) x v = D (k + 1) x)
    (hχ : Differentiable ℝ χ) (hχv : ∀ x, fderiv ℝ χ x v = a * χ x) (hχn : ∀ x, ‖χ x‖ = 1)
    (n : ℕ) (hI : ∀ k ≤ n, Integrable (D k)) :
    ‖a‖ ^ n * ‖∫ x, D 0 x * χ x‖ ≤ ∫ x, ‖D n x‖ := by
  have := ibp_iter D χ v a hD hDv hχ hχv hχn n hI
  have h := congrArg norm this
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  rw [h]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext x; rw [norm_mul, hχn, mul_one]
end Ad3.LR.B.Ibp
