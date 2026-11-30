-- Prove2me | Theorems.hex_28.hex_49.Thm_LeastSquares_linearEntropyIntegral_le
-- name    : LeastSquares.linearEntropyIntegral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:01.440251+00:00
-- url     : https://prove2.me/theorems/28496348-b64b-5f03-af8c-b2aba77b4d69
-- title:
--   Least Squares: linear Entropy Integral le
-- statement:
--   The main entropy integral bound for linear regression.
--       Using D = 2δ (diameter bound from diam_linearLocalizedBallImage_le),
--       the entropy integral is bounded by a constant times δ√d.
--
--       This bound follows from:
--       1. linearEntropyIntegral_le_explicit: bound by ∫₀^{2δ} √(d·log(1+2δ/ε)) dε
--       2. Change of variables ε = 2δu: = 2δ · ∫₀^1 √(d·log(1+1/u)) du
--       3. Comparison with ∫₀^1 √(d·log(1+2/u)) du (since log(1+1/u) ≤ log(1+2/u))
--       4. Factor out √d and use integral_constant_lt_two
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L385-L496
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L385-L496

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearEntropyIntegral_le (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    linearEntropyIntegral n d δ (2*δ) x < 4 * δ * Real.sqrt d := by sorry
