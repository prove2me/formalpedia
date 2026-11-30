-- Prove2me | Theorems.hex_29.hex_7b.Thm_LeastSquares_Z_le_sigma_mul_localComplexity
-- name    : LeastSquares.Z_le_sigma_mul_localComplexity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:32.475433+00:00
-- url     : https://prove2.me/theorems/297b372b-dca4-5230-9a20-5f0077edb1e0
-- title:
--   Least Squares: Z le sigma mul local Complexity
-- statement:
--   Z(u) ≤ σ * (local Gaussian complexity at radius u)
--
--   Note: Z(u) uses sphere while G_n uses ball, so Z(u) ≤ σ * G_n(u).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L393-L568
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L393-L568

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.Z_le_sigma_mul_localComplexity (n : ℕ) (hn : 0 < n) (σ : ℝ) (H : Set (X → ℝ)) (u : ℝ)
    (x : Fin n → X) (w : Fin n → ℝ) (hσ : 0 < σ) :
    Z_supremum n σ H u x w ≤ σ * (⨆ g ∈ localizedBall H u x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) := by sorry
