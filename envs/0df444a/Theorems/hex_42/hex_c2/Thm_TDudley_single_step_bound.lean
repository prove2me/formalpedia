-- Prove2me | Theorems.hex_42.hex_c2.Thm_TDudley_single_step_bound
-- name    : TDudley.single_step_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:47.064843+00:00
-- url     : https://prove2.me/theorems/42c2ff1f-6d2c-5080-9662-3dffb8163713
-- title:
--   TDudley: single step bound
-- statement:
--   The TDudley construction uses the single step bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L327-L346
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L327-L346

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

theorem TDudley.single_step_bound
  {α : Type*}
  {U : ℕ → Set α}
  (hU_finite : ∀ k, (U k).Finite)
  {pi_map : (k : ℕ) → U (k + 1) → U k}
  {X : α → ℝ}
  (gamma : ℕ → α)
  (k : ℕ)
  (h_chain_step : ∃ (h_succ : gamma (k + 2) ∈ U (k + 2)), gamma (k + 1) = pi_map (k + 1) ⟨gamma (k + 2), h_succ⟩)
  :
  |X (gamma (k + 2)) - X (gamma (k + 1))| ≤ ⨆ (u : U (k + 2)), |X u - X (pi_map (k + 1) u)| := by sorry
