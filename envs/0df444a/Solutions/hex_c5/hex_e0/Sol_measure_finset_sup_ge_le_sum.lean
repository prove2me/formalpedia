-- Prove2me | solution 1 for measure_finset_sup_ge_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:46.61702+00:00
-- url     : https://prove2.me/submissions/67ebed27-9971-4d49-a69a-3d91cc775e69

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure

set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
theorem _root_.solution {ι : Type*} {μ : Measure Ω}
    {X : ι → Ω → ℝ} {u : ℝ} {s : Finset ι} (hs : s.Nonempty) :
    μ {ω | u ≤ s.sup' hs (fun i => X i ω)} ≤ ∑ i ∈ s, μ {ω | u ≤ X i ω} := by
  -- {ω | u ≤ sup_i X_i ω} ⊆ ⋃_i {ω | u ≤ X_i ω}
  have h_subset : {ω | u ≤ s.sup' hs (fun i => X i ω)} ⊆ ⋃ i ∈ s, {ω | u ≤ X i ω} := by
    intro ω hω
    simp only [mem_setOf_eq] at hω
    rw [mem_iUnion₂]
    by_contra h_neg
    push Not at h_neg
    have h_bound : ∀ i ∈ s, X i ω < u := by
      intro i hi
      simp only [mem_setOf_eq, not_le] at h_neg
      exact h_neg i hi
    have h_sup_lt : s.sup' hs (fun i => X i ω) < u := by
      rw [Finset.sup'_lt_iff]
      exact h_bound
    exact absurd hω (not_le.mpr h_sup_lt)
  calc μ {ω | u ≤ s.sup' hs (fun i => X i ω)}
    _ ≤ μ (⋃ i ∈ s, {ω | u ≤ X i ω}) := measure_mono h_subset
    _ ≤ ∑ i ∈ s, μ {ω | u ≤ X i ω} := measure_biUnion_finset_le s _
