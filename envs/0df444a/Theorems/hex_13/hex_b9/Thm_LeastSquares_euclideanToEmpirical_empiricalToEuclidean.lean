-- Prove2me | Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
-- name    : LeastSquares.euclideanToEmpirical_empiricalToEuclidean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:12.090174+00:00
-- url     : https://prove2.me/theorems/13b9d53f-6a75-5cf9-89f1-c9b456860d4e
-- title:
--   Least Squares: euclidean To Empirical empirical To Euclidean
-- statement:
--   The Least Squares construction uses the euclidean To Empirical empirical To Euclidean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L54-L56
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L54-L56

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.euclideanToEmpirical_empiricalToEuclidean (v : EmpiricalSpace n) :
    euclideanToEmpirical n (empiricalToEuclidean n v) = v := by sorry
