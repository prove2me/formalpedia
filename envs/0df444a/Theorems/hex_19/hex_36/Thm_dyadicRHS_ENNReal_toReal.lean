-- Prove2me | Theorems.hex_19.hex_36.Thm_dyadicRHS_ENNReal_toReal
-- name    : dyadicRHS_ENNReal_toReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:44.908388+00:00
-- url     : https://prove2.me/theorems/19367064-f812-5e91-8744-525796ee2f92
-- title:
--   dyadic RHS ENNReal to Real: dyadic RHS ENNReal to Real
-- statement:
--   The ENNReal and real dyadic RHS are related by toReal when the ENNReal version is finite.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L660-L695
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L660-L695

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

theorem dyadicRHS_ENNReal_toReal {s : Set A} {D : ℝ} {K : ℕ}
    (hD : 0 < D) :
    (dyadicRHS_ENNReal s D K).toReal = dyadicRHS_real s D K := by sorry
