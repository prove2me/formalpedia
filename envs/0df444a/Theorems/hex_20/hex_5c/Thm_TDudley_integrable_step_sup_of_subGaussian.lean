-- Prove2me | Theorems.hex_20.hex_5c.Thm_TDudley_integrable_step_sup_of_subGaussian
-- name    : TDudley.integrable_step_sup_of_subGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:12.200056+00:00
-- url     : https://prove2.me/theorems/205c27cd-0802-5a49-804e-1703525b0b88
-- title:
--   TDudley: integrable step sup of sub Gaussian
-- statement:
--   Finite step suprema of sub-Gaussian increments are integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1597-L1628
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1597-L1628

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

theorem TDudley.integrable_step_sup_of_subGaussian
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  {V : Set α} (hV_fin : V.Finite) (hV_subset : V ⊆ T)
  (f : α → α) (hf : ∀ z ∈ V, f z ∈ T) :
  Integrable (fun ω => ⨆ z ∈ V, |X ω z - X ω (f z)|) P := by sorry
