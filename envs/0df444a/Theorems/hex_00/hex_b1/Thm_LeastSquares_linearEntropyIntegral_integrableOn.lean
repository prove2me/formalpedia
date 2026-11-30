-- Prove2me | Theorems.hex_00.hex_b1.Thm_LeastSquares_linearEntropyIntegral_integrableOn
-- name    : LeastSquares.linearEntropyIntegral_integrableOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:24.80815+00:00
-- url     : https://prove2.me/theorems/00b18e30-a0fd-52f1-8c1f-3348f714ec66
-- title:
--   Least Squares: linear Entropy Integral integrable On
-- statement:
--   Integrability of the explicit entropy bound function.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L507-L628
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L507-L628

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearEntropyIntegral_integrableOn {δ D : ℝ} (hδ : 0 < δ) (hDδ : D ≤ 2 * δ) :
    MeasureTheory.IntegrableOn
      (fun ε => Real.sqrt (d * Real.log (1 + 2 * δ / ε))) (Set.Ioc 0 D) := by sorry
