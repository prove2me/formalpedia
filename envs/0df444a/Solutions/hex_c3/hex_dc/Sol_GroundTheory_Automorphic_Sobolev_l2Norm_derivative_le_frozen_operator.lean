-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.l2Norm_derivative_le_frozen_operator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:37.358797+00:00
-- url     : https://prove2.me/submissions/08cf30c1-66bc-41fb-b2f4-d8c999389729

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Theorems.hex_7b.hex_85.Thm_GroundTheory_Automorphic_Sobolev_integral_hsD_sq
import Theorems.hex_ec.hex_94.Thm_GroundTheory_Automorphic_Sobolev_integral_norm_sq_frozenOp
import Theorems.hex_34.hex_0e.Thm_GroundTheory_Automorphic_Sobolev_integrable_frozen_fourier
import Theorems.hex_81.hex_03.Thm_GroundTheory_Automorphic_Sobolev_norm_pderiv_le_hsD
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_53.hex_d0.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_eq_sqrt_integral_sq
import Theorems.hex_16.hex_8f.Thm_GroundTheory_Automorphic_Sobolev_memLp_two_of_continuous_hasCompactSupport
import Theorems.hex_78.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_pdT_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply


section
namespace GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
section Plancherel
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
end Plancherel
section Symbol
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Symbol
section Helpers
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
private theorem continuous_pdT' (hv : ContDiff ℝ ∞ v) {k : ℕ} (J : Fin k → Fin n) :
    Continuous (pdT J v) :=
  (continuous_eval_const _).comp (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top))
private theorem pdT_eq_zero' {k : ℕ} (J : Fin k → Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport v) : pdT J v x = 0 := by
  have : iteratedFDeriv ℝ k v x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_iteratedFDeriv_subset k h)
  rw [pdT_apply, this, zero_apply]
private theorem continuous_hsD' (hv : ContDiff ℝ ∞ v) (k : ℕ) : Continuous (hsD k v) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun J _ ↦ (continuous_pdT' hv J).norm.pow 2)
private theorem hsD_eq_zero' (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport v) :
    hsD k v x = 0 := by
  simp [hsD, pdT_eq_zero' _ hx]
private theorem memLp_hsD' (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (k : ℕ) :
    MemLp (hsD k v) 2 volume :=
  memLp_two_of_continuous_hasCompactSupport (continuous_hsD' hv k) (hvc.mono' fun x hx ↦ by
    by_contra h
    exact hx (hsD_eq_zero' k h))
private theorem pderiv_eq_zero' (α : Fin n → ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport v) : pderiv α v x = 0 := by
  have h := norm_pderiv_le_hsD (v := v) α x
  rw [hsD_eq_zero' _ hx] at h
  exact norm_le_zero_iff.1 h
private theorem continuous_pderiv' (hv : ContDiff ℝ ∞ v) (α : Fin n → ℕ) :
    Continuous (pderiv α v) :=
  (continuous_eval_const _).comp (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top))
end Helpers
section Estimate
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Estimate
section Pointwise
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
end Pointwise
end
end GroundTheory.Automorphic.Sobolev
end

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {c : ℝ} (hc : 0 < c) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hσ : ∀ ξ : EuclideanSpace ℝ (Fin n), c * ‖ξ‖ ^ m ≤ ‖prinSymbol A a m x₀ ξ‖)
    {v : EuclideanSpace ℝ (Fin n) → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    l2n (hsD m v) ≤ c⁻¹ * l2n (fun x ↦ ‖frozenOp A a m x₀ v x‖) := by
  have hP : MemLp (fun x ↦ ‖frozenOp A a m x₀ v x‖) 2 volume := by
    refine memLp_two_of_continuous_hasCompactSupport ?_ (hvc.mono' fun x hx ↦ ?_)
    · exact (continuous_finsetSum _ fun α _ ↦ continuous_const.mul
        (continuous_pderiv' hv α)).norm
    · by_contra h
      apply hx
      simp [frozenOp, pderiv_eq_zero' _ h]
  rw [l2Norm_eq_sqrt_integral_sq (memLp_hsD' hv hvc m), l2Norm_eq_sqrt_integral_sq hP,
    integral_hsD_sq hv hvc, integral_norm_sq_frozenOp hv hvc x₀]
  have hci : c⁻¹ = Real.sqrt ((c⁻¹) ^ 2) := (Real.sqrt_sq (inv_nonneg.2 hc.le)).symm
  rw [hci, ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all _ fun ξ ↦ by positivity)
    ((integrable_frozen_fourier hv hvc x₀).const_mul _) (ae_of_all _ fun ξ ↦ ?_))
  have h2 : ‖ξ‖ ^ m ≤ c⁻¹ * ‖prinSymbol A a m x₀ ξ‖ := by
    rw [le_inv_mul_iff₀ hc]
    exact hσ ξ
  have h3 : (‖ξ‖ ^ m) ^ 2 ≤ (c⁻¹ * ‖prinSymbol A a m x₀ ξ‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  calc ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ m * ‖𝓕 v ξ‖ ^ 2
      = (2 * π) ^ (2 * m) * (‖ξ‖ ^ m) ^ 2 * ‖𝓕 v ξ‖ ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
    _ ≤ (2 * π) ^ (2 * m) * (c⁻¹ * ‖prinSymbol A a m x₀ ξ‖) ^ 2 * ‖𝓕 v ξ‖ ^ 2 := by gcongr
    _ = (c⁻¹) ^ 2 * ((2 * π) ^ (2 * m) * ‖prinSymbol A a m x₀ ξ‖ ^ 2 * ‖𝓕 v ξ‖ ^ 2) := by ring
end GroundTheory.Automorphic.Sobolev
