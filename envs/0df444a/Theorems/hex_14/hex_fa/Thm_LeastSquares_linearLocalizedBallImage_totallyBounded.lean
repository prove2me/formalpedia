-- Prove2me | Theorems.hex_14.hex_fa.Thm_LeastSquares_linearLocalizedBallImage_totallyBounded
-- name    : LeastSquares.linearLocalizedBallImage_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:24.814572+00:00
-- url     : https://prove2.me/theorems/14fa17c4-3937-5dab-a033-4e4f33bd0c37
-- title:
--   Least Squares: linear Localized Ball Image totally Bounded
-- statement:
--   The linearLocalizedBallImage is totally bounded (as a finite-dimensional compact set image).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L50-L104
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L50-L104

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearLocalizedBallImage_totallyBounded (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    TotallyBounded (linearLocalizedBallImage n d δ x) := by sorry
