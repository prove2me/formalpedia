-- Prove2me | Theorems.hex_32.hex_aa.Thm_sqrt_eq_rpow_half
-- name    : sqrt_eq_rpow_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:59:54.409997+00:00
-- url     : https://prove2.me/theorems/32aa23f3-8cb3-578d-b6ab-64e67ee2bf0c
-- title:
--   sqrt eq rpow half: sqrt eq rpow half
-- statement:
--   √t = t^(1/2) for non-negative t
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L131-L132
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L131-L132

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem sqrt_eq_rpow_half (t : ℝ) : Real.sqrt t = t ^ ((2 : ℝ)⁻¹) := by sorry
