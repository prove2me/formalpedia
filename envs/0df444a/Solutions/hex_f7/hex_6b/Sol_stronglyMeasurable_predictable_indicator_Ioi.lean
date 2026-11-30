-- Prove2me | solution 1 for stronglyMeasurable_predictable_indicator_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:20:57.877424+00:00
-- url     : https://prove2.me/submissions/60890316-c8c2-403c-ad9e-4f4e7be943ed

import Theorems.hex_75.hex_cf.Thm_stoppedValue_predictablePart_tauMesh_le
import Definitions.hex_fc.hex_e2.Def_BrownianMotion_StochasticIntegral_ClassD_F000
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Notation
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh


theorem solution {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [Zero E] {𝓕 : Filtration ι mΩ} {i : ι}
    {f : Ω → E} (hf : StronglyMeasurable[𝓕 i] f) :
    StronglyMeasurable[𝓕.predictable]
      ((Set.Ioi i ×ˢ Set.univ).indicator fun p : ι × Ω ↦ f p.2) := by
  classical
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  let F (n : ℕ) (p : ι × Ω) : E :=
    (Set.Ioi i ×ˢ Set.univ).indicator (fun p : ι × Ω ↦ hf.approx n p.2) p
  refine ⟨fun n ↦ SimpleFunc.mk (F n) (fun b ↦ ?_) ?_, fun p ↦ ?_⟩
  · have hA (s : Set E) : MeasurableSet[𝓕 i] (hf.approx n ⁻¹' s) := by
      let : MeasurableSpace Ω := 𝓕 i
      exact (hf.approx n).measurableSet_preimage s
    by_cases hb : b = 0
    · have h_eq : F n ⁻¹' {b} = (Set.Ioi i ×ˢ (hf.approx n ⁻¹' {b}ᶜ))ᶜ := by
        ext p
        by_cases hp : i < p.1 <;> simp [F, Set.indicator_apply, hp, hb]
      rw [h_eq]
      exact (measurableSet_predictable_Ioi_prod (hA _)).compl
    · have h_eq : F n ⁻¹' {b} = Set.Ioi i ×ˢ (hf.approx n ⁻¹' {b}) := by
        ext p
        by_cases hp : i < p.1 <;> simp [F, Set.indicator_apply, hp, Ne.symm hb]
      rw [h_eq]
      exact measurableSet_predictable_Ioi_prod (hA _)
  · have h_fin : (Set.range (hf.approx n)).Finite := by
      let : MeasurableSpace Ω := 𝓕 i
      exact (hf.approx n).finite_range
    refine (h_fin.insert 0).subset ?_
    rintro _ ⟨p, rfl⟩
    by_cases hp : i < p.1 <;> simp [F, Set.indicator_apply, hp]
  · by_cases hp : i < p.1
    · simpa [F, Set.indicator_apply, hp] using hf.tendsto_approx p.2
    · simpa [F, Set.indicator_apply, hp] using tendsto_const_nhds
