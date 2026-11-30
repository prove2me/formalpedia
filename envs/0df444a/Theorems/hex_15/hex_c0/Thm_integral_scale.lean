-- Prove2me | Theorems.hex_15.hex_c0.Thm_integral_scale
-- name    : integral_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:56.482165+00:00
-- url     : https://prove2.me/theorems/15c0f704-430b-5fc7-bab1-49005be3f825
-- title:
--   integral scale: integral scale
-- statement:
--   Helper: Scaling the integral ∫₀^δ f(s) ds = δ ∫₀^1 f(δu) du via change of variable
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L428-L433
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L428-L433

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem integral_scale {f : ℝ → ℝ} {δ : ℝ} (_hδ : 0 < δ) (_hf : IntervalIntegrable f volume 0 δ) :
    ∫ s in (0 : ℝ)..δ, f s = δ * ∫ u in (0 : ℝ)..1, f (δ * u) := by sorry
