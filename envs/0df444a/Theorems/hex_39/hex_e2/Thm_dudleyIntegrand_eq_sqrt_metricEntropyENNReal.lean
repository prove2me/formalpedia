-- Prove2me | Theorems.hex_39.hex_e2.Thm_dudleyIntegrand_eq_sqrt_metricEntropyENNReal
-- name    : dudleyIntegrand_eq_sqrt_metricEntropyENNReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:38.233627+00:00
-- url     : https://prove2.me/theorems/39e29f0d-2065-52a9-aa80-55a8a113b0a4
-- title:
--   dudley Integrand eq sqrt metric Entropy ENNReal: dudley Integrand eq sqrt metric Entropy ENNReal
-- statement:
--   The dudley Integrand eq sqrt metric Entropy ENNReal construction uses the dudley Integrand eq sqrt metric Entropy ENNReal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L414-L415
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L414-L415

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

theorem dudleyIntegrand_eq_sqrt_metricEntropyENNReal (eps : ℝ) (s : Set A) :
    dudleyIntegrand eps s = ENNReal.ofReal (Real.sqrt (metricEntropy eps s)) := by sorry
