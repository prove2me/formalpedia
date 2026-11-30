-- Prove2me | Theorems.hex_0c.hex_f9.Thm_sqrt_log_card_le_sqrtEntropy_of_card_le
-- name    : sqrt_log_card_le_sqrtEntropy_of_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:00.363447+00:00
-- url     : https://prove2.me/theorems/0cf9afd4-e0ee-59fe-b241-5d6df2c13dec
-- title:
--   sqrt log card le sqrt Entropy of card le: sqrt log card le sqrt Entropy of card le
-- statement:
--   If a finset has cardinality ≤ coveringNumber(eps, s), then √(log card) ≤ sqrtEntropy.
--       This is the key lemma for using GoodDyadicNets in the Dudley bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L255-L306
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L255-L306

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

theorem sqrt_log_card_le_sqrtEntropy_of_card_le {eps : ℝ} {s : Set A} {n : ℕ}
    (heps : 0 < eps) (hs : TotallyBounded s)
    (hle : (n : WithTop ℕ) ≤ coveringNumber eps s) :
    Real.sqrt (Real.log n) ≤ sqrtEntropy eps s := by sorry
