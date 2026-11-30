-- Prove2me | Theorems.hex_34.hex_10.Thm_entropyIntegralENNRealTrunc_le
-- name    : entropyIntegralENNRealTrunc_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:13.481917+00:00
-- url     : https://prove2.me/theorems/3410b11a-6f0f-5933-b648-273fbb059696
-- title:
--   entropy Integral ENNReal Trunc le: entropy Integral ENNReal Trunc le
-- statement:
--   The truncated ENNReal entropy integral is bounded by the full integral.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1323-L1332
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1323-L1332

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem entropyIntegralENNRealTrunc_le
    {s : Set A} {D : ℝ} (hD : 0 < D) (K : ℕ) :
    entropyIntegralENNRealTrunc s (D * 2^(-(K:ℤ))) D ≤ entropyIntegralENNReal s D := by sorry
