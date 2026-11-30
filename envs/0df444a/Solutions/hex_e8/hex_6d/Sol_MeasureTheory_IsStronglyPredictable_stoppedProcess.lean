-- Prove2me | solution 1 for MeasureTheory.IsStronglyPredictable.stoppedProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:41:28.234152+00:00
-- url     : https://prove2.me/submissions/b3c19661-2888-4d7e-816f-1ccaeeb3e3d4

import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_fe.hex_1e.Thm_MeasureTheory_continuousWithinAt_indicator_coe_le
import Theorems.hex_a5.hex_5f.Thm_MeasureTheory_continuousWithinAt_indicator_lt_coe
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping

/-
Copyright (c) 2025 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Greg Neustroev, Shehzad Hathi
-/

/-!
# Progressively Measurable σ-algebra

This file defines the progressively measurable σ-algebra associated to a filtration, as well as the
notion of predictable processes. We prove that predictable processes are progressively measurable
and adapted. We also give an equivalent characterization of predictability for discrete processes.

## Main definitions

* `Filtration.rightCont`: The right continuation of a filtration.
* `Filtration.Predictable`: The predictable σ-algebra associated to a filtration.
* `Filtration.IsPredictable`: A process is predictable if it is measurable with respect to the
  predictable σ-algebra.

## Main results

* `Filtration.IsPredictable.progMeasurable`: A predictable process is progressively measurable.
* `Filtration.IsPredictable.measurable_succ`: `u` is a discrete predictable process iff
  `u (n + 1)` is `𝓕 n`-measurable and `u 0` is `𝓕 0`-measurable.
* `MeasureTheory.StronglyAdapted.isPredictable_of_leftContinuous`: A left-continuous adapted
  process is predictable if the index set is `DenselyOrdered`.

## Implementation note

To avoid requiring a `TopologicalSpace` instance on `ι` in the definition of `rightCont`,
we endow `ι` with the order topology `Preorder.topology` inside the definition.
Say you write a statement about `𝓕₊` which does not require a `TopologicalSpace` structure on `ι`,
but you wish to use a statement which requires a topology (such as `rightCont_def`).
Then you can endow `ι` with the order topology by writing
```lean
  letI := Preorder.topology ι
  haveI : OrderTopology ι := ⟨rfl⟩
```

## Notation

* Given a filtration `𝓕`, its right continuation is denoted `𝓕₊` (type `₊` with `;_+`).
-/


open Filter Function MeasureTheory Order Set TopologicalSpace

open scoped NNReal ENNReal Topology

open MeasureTheory

section IsStronglyPredictable

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] [TopologicalSpace E]

end IsStronglyPredictable

variable {ι : Type*} [LinearOrder ι] [OrderBot ι]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

variable {β : Type*} {mβ : MeasurableSpace β} [TopologicalSpace β] [PseudoMetrizableSpace β]
variable {X : ι → Ω → β}

/- a 'rounded down' function is predictable -/

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [DenselyOrdered ι]



variable [MeasurableSpace ι] [BorelSpace ι] [PseudoMetrizableSpace ι] [AddMonoid β]
  [ContinuousAdd β] {τ : Ω → WithTop ι}


theorem solution (hX : IsStronglyPredictable 𝓕 X)
    (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (stoppedProcess X τ) := by
  -- the set `{(t, ω) | t ≤ τ ω}` is predictable, since its indicator is adapted and left-continuous
  have h_set : MeasurableSet[𝓕.predictable] {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} := by
    let f : ι → Ω → ℝ := fun t ↦ {ω | (t : WithTop ι) ≤ τ ω}.indicator fun _ ↦ 1
    have hf : IsStronglyPredictable 𝓕 f := by
      refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ ?_) fun ω a ↦ ?_
      · exact stronglyMeasurable_const.indicator (hτ.measurableSet_ge t)
      · exact continuousWithinAt_indicator_coe_le (τ ω) (1 : ℝ) a
    have h_eq : {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} = uncurry f ⁻¹' {1} := by
      ext ⟨t, ω⟩
      by_cases hp : (t : WithTop ι) ≤ τ ω <;> simp [f, hp]
    rw [h_eq]
    exact hf.measurable (measurableSet_singleton 1)
  -- the process `1_{τ < t} X_τ` is adapted and left-continuous
  let Z : ι → Ω → β := fun t ↦
    {ω | τ ω < (t : WithTop ι)}.indicator (MeasureTheory.stoppedProcess X τ t)
  have hZ : IsStronglyPredictable 𝓕 Z := by
    refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ ?_) fun ω a ↦ ?_
    · exact ((hX.isStronglyProgressive.stoppedProcess hτ).stronglyAdapted t).indicator
        (hτ.measurableSet_lt t)
    · refine (continuousWithinAt_indicator_lt_coe (τ ω) (X (τ ω).untopA ω) a).congr
        (fun t _ ↦ ?_) ?_
      · by_cases ht : τ ω < (t : WithTop ι)
        · simp [Z, ht, stoppedProcess_eq_of_ge ht.le]
        · simp [Z, ht]
      · by_cases ht : τ ω < (a : WithTop ι)
        · simp [Z, ht, stoppedProcess_eq_of_ge ht.le]
        · simp [Z, ht]
  have h_eq : uncurry (MeasureTheory.stoppedProcess X τ)
      = {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2}.indicator (uncurry X) + uncurry Z := by
    ext ⟨t, ω⟩
    by_cases hp : (t : WithTop ι) ≤ τ ω
    · simp [Z, hp, not_lt.2 hp, stoppedProcess_eq_of_le hp]
    · simp [Z, hp, not_le.1 hp]
  rw [IsStronglyPredictable, h_eq]
  exact (StronglyMeasurable.indicator hX h_set).add hZ
