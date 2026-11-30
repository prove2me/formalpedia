-- Prove2me | Theorems.hex_3a.hex_be.Thm_LeastSquares_linearEntropyIntegralENNReal_ne_top
-- name    : LeastSquares.linearEntropyIntegralENNReal_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:06.424413+00:00
-- url     : https://prove2.me/theorems/3abecfb8-d322-5264-8d33-c931df48385e
-- title:
--   Least Squares: linear Entropy Integral ENNReal ne top
-- statement:
--   The entropy integral ENNReal for linear regression is finite.
--       This uses the fact that linearEntropyIntegral has an explicit finite bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L632-L659
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L632-L659

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearEntropyIntegralENNReal_ne_top (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    entropyIntegralENNReal (linearLocalizedBallImage n d δ x) (2*δ) ≠ ⊤ := by sorry
