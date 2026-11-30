-- Prove2me | Theorems.hex_26.hex_06.Thm_entropyIntegralTrunc_tendsto_entropyIntegral
-- name    : entropyIntegralTrunc_tendsto_entropyIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:04.391964+00:00
-- url     : https://prove2.me/theorems/2606cfcc-7854-5b43-a4a2-605df2caabcb
-- title:
--   entropy Integral Trunc tendsto entropy Integral: entropy Integral Trunc tendsto entropy Integral
-- statement:
--   Truncated entropy integral converges to full entropy integral as K → ∞.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1409-L1428
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1409-L1428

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

theorem entropyIntegralTrunc_tendsto_entropyIntegral
    {s : Set A} {D : ℝ}
    (hD : 0 < D)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤) :
    Filter.Tendsto (fun K : ℕ => entropyIntegralTrunc s (D * 2^(-(K:ℤ))) D)
      Filter.atTop (nhds (entropyIntegral s D)) := by sorry
