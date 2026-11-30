-- Prove2me | solution 1 for TDudley.integrable_basepoint_sup_of_subGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:14.602832+00:00
-- url     : https://prove2.me/submissions/4fe86f7f-13b7-4524-86f4-03dcffd735db

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_20.hex_5c.Thm_TDudley_integrable_step_sup_of_subGaussian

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
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  {U : Set α} (hU_fin : U.Finite) (hU_subset : U ⊆ T)
  {u₀ : α} (hu₀ : u₀ ∈ U) :
  Integrable (fun ω => ⨆ u ∈ U, |X ω u - X ω u₀|) P :=
    integrable_step_sup_of_subGaussian h_sg hU_fin hU_subset (fun _ => u₀)
      (fun _ _ => hU_subset hu₀)
end TDudley
