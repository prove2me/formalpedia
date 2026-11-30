-- Prove2me | Theorems.hex_45.hex_bd.Thm_LeastSquares_designMatrixRank_eq_d_of_injective
-- name    : LeastSquares.designMatrixRank_eq_d_of_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:22.479085+00:00
-- url     : https://prove2.me/theorems/45bd17ce-8c51-54e2-addf-7d41f133c73c
-- title:
--   Least Squares: design Matrix Rank eq d of injective
-- statement:
--   Rank equals d when X is injective (backward compatibility)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L324-L328
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L324-L328

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixRank_eq_d_of_injective (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (designMatrixMul x)) :
    designMatrixRank x = d := by sorry
