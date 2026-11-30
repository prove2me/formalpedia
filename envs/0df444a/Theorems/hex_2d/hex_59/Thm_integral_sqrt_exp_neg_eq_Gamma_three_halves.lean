-- Prove2me | Theorems.hex_2d.hex_59.Thm_integral_sqrt_exp_neg_eq_Gamma_three_halves
-- name    : integral_sqrt_exp_neg_eq_Gamma_three_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:59:58.101894+00:00
-- url     : https://prove2.me/theorems/2d593452-5bdf-505d-b9e5-626a971ad463
-- title:
--   integral sqrt exp neg eq Gamma three halves: integral sqrt exp neg eq Gamma three halves
-- statement:
--   The integral ∫₀^∞ t^(1/2) * e^(-t) dt = Γ(3/2) = √π/2.
--   This is a direct consequence of the Gamma function integral representation.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L116-L128
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L116-L128

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem integral_sqrt_exp_neg_eq_Gamma_three_halves :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ)⁻¹) * Real.exp (-t) =
    Real.sqrt Real.pi / 2 := by sorry
