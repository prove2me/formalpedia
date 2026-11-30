-- Prove2me | Theorems.hex_30.hex_35.Thm_metricEntropyOfNat_mono
-- name    : metricEntropyOfNat_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:53:55.785627+00:00
-- url     : https://prove2.me/theorems/30359796-13e0-5e63-9e5a-31bc11a8f56a
-- title:
--   metric Entropy Of Nat mono: metric Entropy Of Nat mono
-- statement:
--   The metric Entropy Of Nat mono construction uses the metric Entropy Of Nat mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L56-L65
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L56-L65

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

theorem metricEntropyOfNat_mono {n m : ℕ} (h : n ≤ m) : metricEntropyOfNat n ≤ metricEntropyOfNat m := by sorry
