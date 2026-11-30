-- Prove2me | Theorems.hex_2f.hex_66.Thm_TDudley_metric_entropy_bound_for_sub_gaussian_maxima_fintype
-- name    : TDudley.metric_entropy_bound_for_sub_gaussian_maxima_fintype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:11.947001+00:00
-- url     : https://prove2.me/theorems/2f666d88-dab8-5d47-b330-e1330af6e8d2
-- title:
--   TDudley: metric entropy bound for sub gaussian maxima fintype
-- statement:
--   The TDudley construction uses the metric entropy bound for sub gaussian maxima fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1076-L1089
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1076-L1089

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

theorem TDudley.metric_entropy_bound_for_sub_gaussian_maxima_fintype
  {α : Type*} [MeasurableSpace α]
  {ι : Type*} [Fintype ι] [Nonempty ι]
  {Y : ι → α → ℝ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  {μ : Measure α} [IsProbabilityMeasure μ]
  (h_sg : ∀ i, IsSubGaussian (Y i) σ_sq μ) :
  ∫ x, (⨆ i, Y i x) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (Fintype.card ι)) := by sorry
