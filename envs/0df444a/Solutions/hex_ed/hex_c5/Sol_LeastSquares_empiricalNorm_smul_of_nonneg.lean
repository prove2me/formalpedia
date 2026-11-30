-- Prove2me | solution 1 for LeastSquares.empiricalNorm_smul_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:54:47.478472+00:00
-- url     : https://prove2.me/submissions/25158d50-31a4-485a-997a-366bc68cd61b

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {f : Fin n → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    empiricalNorm n (α • f) = α * empiricalNorm n f := by
  unfold empiricalNorm
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ i, (α * f i) ^ 2 = α ^ 2 * f i ^ 2 := fun i => by ring
  simp only [h1]
  rw [← Finset.mul_sum]
  -- Goal: √(n⁻¹ * (α² * Σf²)) = α * √(n⁻¹ * Σf²)
  have h2 : (n : ℝ)⁻¹ * (α ^ 2 * ∑ i : Fin n, f i ^ 2) = α ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i ^ 2) := by
    ring
  rw [h2]
  rw [Real.sqrt_mul (sq_nonneg α)]
  rw [Real.sqrt_sq hα]
end LeastSquares
