-- Prove2me | Theorems.hex_1c.hex_a5.Thm_TDudley_basepoint_to_pairwise
-- name    : TDudley.basepoint_to_pairwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:36.078171+00:00
-- url     : https://prove2.me/theorems/1ca5bae5-d4c3-592d-a363-52b63f01aa81
-- title:
--   TDudley: basepoint to pairwise
-- statement:
--   The TDudley construction uses the basepoint to pairwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1581-L1594
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1581-L1594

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

theorem TDudley.basepoint_to_pairwise
  {α : Type*}
  {U : Set α} (hU_fin : U.Finite)
  {X : α → ℝ}
  {u₀ : α} (hu₀ : u₀ ∈ U)
  :
  (⨆ u ∈ U, |X u - X u₀|) ≤ ⨆ u ∈ U, ⨆ v ∈ U, |X u - X v| := by sorry
