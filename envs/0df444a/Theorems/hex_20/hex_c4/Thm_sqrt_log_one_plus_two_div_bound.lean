-- Prove2me | Theorems.hex_20.hex_c4.Thm_sqrt_log_one_plus_two_div_bound
-- name    : sqrt_log_one_plus_two_div_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:02:56.156772+00:00
-- url     : https://prove2.me/theorems/20c45550-c54f-507e-ab96-3f14489a51b0
-- title:
--   sqrt log one plus two div bound: sqrt log one plus two div bound
-- statement:
--   Pointwise bound: √(log(1 + 2/u)) ≤ √(log 3) + √(-log u) for u ∈ (0, 1)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L67-L81
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L67-L81

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem sqrt_log_one_plus_two_div_bound {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Real.sqrt (Real.log (1 + 2 / u)) ≤
    Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u) := by sorry
