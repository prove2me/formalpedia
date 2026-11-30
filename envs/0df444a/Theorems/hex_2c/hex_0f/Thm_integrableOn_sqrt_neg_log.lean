-- Prove2me | Theorems.hex_2c.hex_0f.Thm_integrableOn_sqrt_neg_log
-- name    : integrableOn_sqrt_neg_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:59:54.428725+00:00
-- url     : https://prove2.me/theorems/2c0f2688-33b6-5996-a12a-24c166424206
-- title:
--   integrable On sqrt neg log: integrable On sqrt neg log
-- statement:
--   Helper: integrability of √(-log u) on Ioo 0 1
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L201-L244
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L201-L244

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem integrableOn_sqrt_neg_log :
    MeasureTheory.IntegrableOn (fun u => Real.sqrt (-Real.log u)) (Set.Ioo (0 : ℝ) 1) volume := by sorry
