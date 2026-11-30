-- Prove2me | Theorems.hex_09.hex_47.Thm_TDudley_telescoping_sum_bound
-- name    : TDudley.telescoping_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:01.027398+00:00
-- url     : https://prove2.me/theorems/09473d92-d677-5046-8b0e-701e7d696797
-- title:
--   TDudley: telescoping sum bound
-- statement:
--   The TDudley construction uses the telescoping sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L312-L321
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L312-L321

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

theorem TDudley.telescoping_sum_bound
  {α : Type*}
  {L : ℕ} (hL : 1 ≤ L)
  (gamma : ℕ → α)
  (X : α → ℝ) :
  |X (gamma L) - X (gamma 1)| ≤ ∑ k ∈ Finset.range (L - 1), |X (gamma (k + 2)) - X (gamma (k + 1))| := by sorry
