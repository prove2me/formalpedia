-- Prove2me | Theorems.hex_2e.hex_05.Thm_LeastSquares_linearEntropyIntegral_rank_le
-- name    : LeastSquares.linearEntropyIntegral_rank_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:15.649389+00:00
-- url     : https://prove2.me/theorems/2e05f79b-8eac-543e-be82-7c46c32ebe42
-- title:
--   Least Squares: linear Entropy Integral rank le
-- statement:
--   The main entropy integral bound using rank: ∫₀^{2δ} √(log N) < 4δ√r where r = rank(X).
--
--       This generalizes linearEntropyIntegral_le by replacing hinj (full rank d) with
--       the weaker assumption hr : 0 < designMatrixRank x, giving a tighter bound when rank < d.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L760-L911
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L760-L911

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearEntropyIntegral_rank_le (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    linearEntropyIntegral n d δ (2*δ) x < 4 * δ * Real.sqrt (designMatrixRank x) := by sorry
