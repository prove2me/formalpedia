-- Prove2me | Theorems.hex_0d.hex_dd.Thm_LeastSquares_smul_mem_linearPredictorClass
-- name    : LeastSquares.smul_mem_linearPredictorClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:56.702138+00:00
-- url     : https://prove2.me/theorems/0ddd85bf-ae99-5b1c-af90-2b6592f21ebf
-- title:
--   Least Squares: smul mem linear Predictor Class
-- statement:
--   Linear predictors are closed under scalar multiplication
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L65-L71
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean#L65-L71

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.smul_mem_linearPredictorClass {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {c : ℝ}
    (hf : f ∈ linearPredictorClass d) :
    c • f ∈ linearPredictorClass d := by sorry
