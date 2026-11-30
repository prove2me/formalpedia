-- Prove2me | Theorems.hex_37.hex_71.Thm_entropyIntegralENNReal_mono_D
-- name    : entropyIntegralENNReal_mono_D
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:39.51762+00:00
-- url     : https://prove2.me/theorems/3771aa45-9b4d-53ee-8c8c-2feddc2241f8
-- title:
--   entropy Integral ENNReal mono D: entropy Integral ENNReal mono D
-- statement:
--   Entropy integral ENNReal is monotone in D.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L440-L449
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L440-L449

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

theorem entropyIntegralENNReal_mono_D {s : Set A} {D₁ D₂ : ℝ}
    (hD : D₁ ≤ D₂) :
    entropyIntegralENNReal s D₁ ≤ entropyIntegralENNReal s D₂ := by sorry
