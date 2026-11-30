-- Prove2me | Theorems.hex_2c.hex_14.Thm_LeastSquares_metricEntropy_linearLocalizedBall_rank_le
-- name    : LeastSquares.metricEntropy_linearLocalizedBall_rank_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:07.286145+00:00
-- url     : https://prove2.me/theorems/2c14d489-a892-51be-927f-0541e998842c
-- title:
--   Least Squares: metric Entropy linear Localized Ball rank le
-- statement:
--   The metric entropy of the linear localized ball is bounded by r * log(1 + 2δ/ε)
--       where r = designMatrixRank x. This follows from the covering number bound N(ε, s) ≤ (1 + 2δ/ε)^r.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L668-L734
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L668-L734

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.metricEntropy_linearLocalizedBall_rank_le (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    metricEntropy ε (linearLocalizedBallImage n d δ x) ≤
    (designMatrixRank x) * Real.log (1 + 2 * δ / ε) := by sorry
