-- Prove2me | Theorems.hex_09.hex_bf.Thm_LeastSquares_linearLocalizedBallImage_eq_empiricalImage
-- name    : LeastSquares.linearLocalizedBallImage_eq_empiricalImage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:24.836699+00:00
-- url     : https://prove2.me/theorems/09bf843f-4281-5cb7-a985-f86121e6f359
-- title:
--   Least Squares: linear Localized Ball Image eq empirical Image
-- statement:
--   The linearLocalizedBallImage equals the empiricalMetricImage of the localizedBall
--       for the linear predictor class. This is the key lemma connecting the two formulations.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L500-L504
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L500-L504

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearLocalizedBallImage_eq_empiricalImage (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    linearLocalizedBallImage n d δ x =
    empiricalMetricImage n x '' localizedBall (linearPredictorClass d) δ x := by sorry
