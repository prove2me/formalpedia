-- Prove2me | Theorems.hex_46.hex_2d.Thm_entropyIntegralENNRealTrunc_mono_K
-- name    : entropyIntegralENNRealTrunc_mono_K
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:59.640362+00:00
-- url     : https://prove2.me/theorems/462d0d3c-f7f3-55a0-add6-f7c082a187ae
-- title:
--   entropy Integral ENNReal Trunc mono K: entropy Integral ENNReal Trunc mono K
-- statement:
--   The truncated ENNReal entropy integral is monotone in K (larger K means smaller δ_K).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1301-L1320
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1301-L1320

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

theorem entropyIntegralENNRealTrunc_mono_K
    {s : Set A} {D : ℝ} (hD : 0 < D) :
    Monotone (fun K : ℕ => entropyIntegralENNRealTrunc s (D * 2^(-(K:ℤ))) D) := by sorry
