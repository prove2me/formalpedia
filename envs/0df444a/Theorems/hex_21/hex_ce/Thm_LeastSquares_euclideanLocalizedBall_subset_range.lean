-- Prove2me | Theorems.hex_21.hex_ce.Thm_LeastSquares_euclideanLocalizedBall_subset_range
-- name    : LeastSquares.euclideanLocalizedBall_subset_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:30.573703+00:00
-- url     : https://prove2.me/theorems/21ce6b4b-d577-5a83-bcee-5079a266441c
-- title:
--   Least Squares: euclidean Localized Ball subset range
-- statement:
--   The euclidean localized ball is contained in the range of X
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L393-L397
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L393-L397

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.euclideanLocalizedBall_subset_range (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    euclideanLocalizedBall n d δ x ⊆ designMatrixRange n d x := by sorry
