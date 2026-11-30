-- Prove2me | solution 1 for LeastSquares.critical_radius_exists_of_complexity_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:50.069786+00:00
-- url     : https://prove2.me/submissions/ad42f3fc-afe2-43cb-935c-897afaa33cee

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {H : Set (X → ℝ)} {x : Fin n → X}
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ δ : ℝ, 0 < δ → LocalGaussianComplexity n H δ x ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ satisfiesCriticalInequality n σ δ H x := by
  set δ := max 1 (2 * Real.sqrt (2 * σ * M))
  use δ
  constructor
  · -- δ > 0
    apply lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · -- satisfiesCriticalInequality
    unfold satisfiesCriticalInequality
    have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hδ_ge : δ ≥ 2 * Real.sqrt (2 * σ * M) := le_max_right _ _
    -- G_n(δ)/δ ≤ M/δ
    have h1 : LocalGaussianComplexity n H δ x / δ ≤ M / δ := by
      apply div_le_div_of_nonneg_right (hbound δ hδ_pos) (le_of_lt hδ_pos)
    -- M/δ ≤ δ/(2σ) ⟺ 2σM ≤ δ²
    have h2 : M / δ ≤ δ / (2 * σ) := by
      rw [div_le_div_iff₀ hδ_pos (by linarith : 0 < 2 * σ)]
      calc M * (2 * σ) = 2 * σ * M := by ring
        _ ≤ (2 * Real.sqrt (2 * σ * M)) ^ 2 := by
          by_cases hM0 : M = 0
          · simp [hM0]
          · have hpos : 0 < 2 * σ * M := by positivity
            rw [mul_pow, sq_sqrt (le_of_lt hpos)]
            nlinarith [sq_nonneg (Real.sqrt (2 * σ * M))]
        _ ≤ δ ^ 2 := by
          have h_sqrt_nonneg : 0 ≤ 2 * Real.sqrt (2 * σ * M) := by positivity
          exact sq_le_sq' (by linarith) hδ_ge
        _ = δ * δ := sq δ
    linarith
end LeastSquares
