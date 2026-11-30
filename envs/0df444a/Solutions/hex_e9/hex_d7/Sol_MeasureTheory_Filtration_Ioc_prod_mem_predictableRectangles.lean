-- Prove2me | solution 1 for MeasureTheory.Filtration.Ioc_prod_mem_predictableRectangles
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:26:49.828059+00:00
-- url     : https://prove2.me/submissions/1e7d3112-79d1-478f-a6b7-899d0a6b8ae0

import Theorems.hex_8d.hex_75.Thm_MeasureTheory_Filtration_singletonBot_prod_mem_predictableRectangles
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003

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

namespace MeasureTheory

section IsStronglyPredictable

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] [TopologicalSpace E]

end IsStronglyPredictable

variable {ι : Type*} [LinearOrder ι] [OrderBot ι]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

variable {β : Type*} {mβ : MeasurableSpace β} [TopologicalSpace β] [PseudoMetrizableSpace β]
variable {X : ι → Ω → β}

/- a 'rounded down' function is predictable -/

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [DenselyOrdered ι]

section StoppedProcess

variable [MeasurableSpace ι] [BorelSpace ι] [PseudoMetrizableSpace ι] [AddMonoid β]
  [ContinuousAdd β] {τ : Ω → WithTop ι}

end StoppedProcess

end MeasureTheory

open MeasureTheory.Filtration

section BackportFiltrationComplete
variable {ι Ω : Type*} {m : MeasurableSpace Ω}
section IsComplete

variable [Preorder ι] {𝓕 : Filtration ι m} {μ ν : Measure Ω}

end IsComplete

end BackportFiltrationComplete

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {E : Type*} [TopologicalSpace E] [PartialOrder ι]

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]

theorem solution (𝓕 : Filtration ι m) (i j : ι) {A : Set Ω}
    (hA : MeasurableSet[𝓕 i] A) :
    Set.Ioc i j ×ˢ A ∈ 𝓕.predictableRectangles := by
  by_cases hij : i < j
  · exact Or.inr ⟨i, j, hij, A, hA, rfl⟩
  · simpa [Set.Ioc_eq_empty hij] using
      singletonBot_prod_mem_predictableRectangles 𝓕 (A := ∅)
        (@MeasurableSet.empty Ω (𝓕 ⊥))
