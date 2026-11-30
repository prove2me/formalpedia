-- Prove2me | Theorems.hex_05.hex_38.Thm_TDudley_dudley_sum_bound
-- name    : TDudley.dudley_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:22.837313+00:00
-- url     : https://prove2.me/theorems/0538eec7-ba3d-537f-8ad1-98fd222ead30
-- title:
--   TDudley: dudley sum bound
-- statement:
--   The TDudley construction uses the dudley sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1343-L1362
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1343-L1362

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley

theorem TDudley.dudley_sum_bound
  {f : ℝ → ℝ}
  {D : ℝ} (hD : 0 < D)
  (hf_antitone : AntitoneOn f (Set.Icc 0 D))
  (L : ℕ) (hL : 1 ≤ L) :
  ∑ k ∈ Finset.range (L - 1), 4 * (D * 2 ^ (-(k + 1 : ℝ))) * f (D * 2 ^ (-(k + 2 : ℝ))) ≤
  16 * ∫ x in Set.Icc (D * 2 ^ (-(L + 1 : ℝ))) (D * 2 ^ (-2 : ℝ)), f x := by sorry
