-- Prove2me | Theorems.hex_22.hex_11.Thm_TDudley_sub_gaussian_max_abs_bound
-- name    : TDudley.sub_gaussian_max_abs_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:00.968567+00:00
-- url     : https://prove2.me/theorems/22111325-2f37-50c3-a068-8c24ebcb342c
-- title:
--   TDudley: sub gaussian max abs bound
-- statement:
--   The TDudley construction uses the sub gaussian max abs bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L454-L487
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L454-L487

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

theorem TDudley.sub_gaussian_max_abs_bound
  {Ω : Type*} [MeasurableSpace Ω]
  {ι : Type*} [Fintype ι] [Nonempty ι]
  {Y : ι → Ω → ℝ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  (h_sg : ∀ i, IsSubGaussian (Y i) σ_sq μ) :
  ∫ ω, (⨆ i, |Y i ω|) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (2 * Fintype.card ι)) := by sorry
