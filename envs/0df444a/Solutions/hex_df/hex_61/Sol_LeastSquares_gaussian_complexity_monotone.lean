-- Prove2me | solution 1 for LeastSquares.gaussian_complexity_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:33.174619+00:00
-- url     : https://prove2.me/submissions/e365fce0-08b9-439d-940b-07cb177b5136

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_bc.hex_04.Thm_LeastSquares_scaled_biSup_le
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
theorem _root_.solution {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {x : Fin n → X} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t)
    -- Integrability hypotheses (required for measure-theoretic argument)
    (hint_t : Integrable (fun w => ⨆ h ∈ localizedBall H t x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall H δ x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    -- Boundedness hypothesis (for supremum to be well-defined)
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall H t x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    LocalGaussianComplexity n H t x / t ≤ LocalGaussianComplexity n H δ x / δ := by
  unfold LocalGaussianComplexity
  rw [div_le_div_iff₀ ht hδ]

  -- Goal: (∫ sup_t) * δ ≤ (∫ sup_δ) * t
  -- Equivalently: (δ/t) * ∫ sup_t ≤ ∫ sup_δ

  -- Rewrite LHS using scalar multiplication
  have h_lhs : (∫ w, ⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|
      ∂(stdGaussianPi n)) * δ =
      t * ((δ / t) * ∫ w, ⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|
      ∂(stdGaussianPi n)) := by
    field_simp

  rw [h_lhs]

  -- Rewrite RHS to have t on the left: (∫ sup_δ) * t = t * (∫ sup_δ)
  rw [mul_comm (∫ w, ⨆ h ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| ∂(stdGaussianPi n)) t]

  -- It suffices to show (δ/t) * ∫ sup_t ≤ ∫ sup_δ, then multiply by t
  apply mul_le_mul_of_nonneg_left _ (le_of_lt ht)

  -- Pull scalar into the integral: c * ∫ f = ∫ c • f
  have h_smul_eq : δ / t * (∫ w, ⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|
      ∂(stdGaussianPi n)) =
      ∫ w, (δ / t) * (⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) ∂(stdGaussianPi n) := by
    rw [← smul_eq_mul, ← integral_smul]
    simp only [smul_eq_mul]
  rw [h_smul_eq]

  -- Apply integral monotonicity
  apply integral_mono (hint_t.const_mul (δ / t)) hint_δ
  intro w

  -- Apply pointwise bound
  exact scaled_biSup_le hH hδ ht hδt (hbdd w)
end LeastSquares
