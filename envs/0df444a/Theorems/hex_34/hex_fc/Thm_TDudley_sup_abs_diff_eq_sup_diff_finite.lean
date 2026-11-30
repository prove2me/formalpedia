-- Prove2me | Theorems.hex_34.hex_fc.Thm_TDudley_sup_abs_diff_eq_sup_diff_finite
-- name    : TDudley.sup_abs_diff_eq_sup_diff_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:20.494152+00:00
-- url     : https://prove2.me/theorems/34fc7a7b-3534-568c-83c8-bbb123a6c9cc
-- title:
--   TDudley: sup abs diff eq sup diff finite
-- statement:
--   The TDudley construction uses the sup abs diff eq sup diff finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1189-L1237
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1189-L1237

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

theorem TDudley.sup_abs_diff_eq_sup_diff_finite {α : Type*} {f : α → ℝ} (S : Set α) (hS : S.Finite) (hS_nonempty : S.Nonempty) :
  (⨆ u ∈ S, ⨆ v ∈ S, |f u - f v|) = (⨆ u ∈ S, ⨆ v ∈ S, f u - f v) := by sorry
