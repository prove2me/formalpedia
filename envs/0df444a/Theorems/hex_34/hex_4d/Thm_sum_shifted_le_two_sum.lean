-- Prove2me | Theorems.hex_34.hex_4d.Thm_sum_shifted_le_two_sum
-- name    : sum_shifted_le_two_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:37.326227+00:00
-- url     : https://prove2.me/theorems/344da6c2-263f-5750-a907-17f1ef009551
-- title:
--   sum shifted le two sum: sum shifted le two sum
-- statement:
--   Each f(j) for j ∈ [1, K+1] appears at most twice when summing f(k+1) + f(k+2).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L347-L398
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L347-L398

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

theorem sum_shifted_le_two_sum {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (K : ℕ) :
    ∑ k ∈ Finset.range K, (f (k + 1) + f (k + 2)) ≤
    2 * ∑ k ∈ Finset.range (K + 2), f k := by sorry
