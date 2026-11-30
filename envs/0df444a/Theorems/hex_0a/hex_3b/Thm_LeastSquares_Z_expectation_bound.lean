-- Prove2me | Theorems.hex_0a.hex_3b.Thm_LeastSquares_Z_expectation_bound
-- name    : LeastSquares.Z_expectation_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:33.598973+00:00
-- url     : https://prove2.me/theorems/0a3b9b18-ea3f-52d7-9e71-15b5c5fcc435
-- title:
--   Least Squares: Z expectation bound
-- statement:
--   E[Z(u)] ≤ u·δ* when u ≥ δ* and critical inequality holds.
--
--   **Proof**: E[Z(u)] ≤ σ·G_n(u) = σ·u·(G_n(u)/u) ≤ σ·u·(G_n(δ*)/δ*) ≤ σ·u·(δ*/(2σ)) = uδ*/2.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L573-L626
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L573-L626

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.Z_expectation_bound (hn : 0 < n) {σ δ_star u : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ_star) (hu : 0 < u) (hδu : δ_star ≤ u)
    (H : Set (X → ℝ)) (hH : IsStarShaped H) (x : Fin n → X)
    (hCI : satisfiesCriticalInequality n σ δ_star H x)
    -- Integrability and boundedness hypotheses
    (hint_u : Integrable (fun w => ⨆ h ∈ localizedBall H u x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall H δ_star x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall H u x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    ∫ w, Z_supremum n σ H u x w ∂(stdGaussianPi n) ≤ u * δ_star := by sorry
