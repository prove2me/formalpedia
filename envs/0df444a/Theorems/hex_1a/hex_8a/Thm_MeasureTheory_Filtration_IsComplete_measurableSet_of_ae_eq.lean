-- Prove2me | Theorems.hex_1a.hex_8a.Thm_MeasureTheory_Filtration_IsComplete_measurableSet_of_ae_eq
-- name    : MeasureTheory.Filtration.IsComplete.measurableSet_of_ae_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:37:46.70966+00:00
-- url     : https://prove2.me/theorems/1a8a2085-6991-4db0-8684-f6242df308f3
-- title:
--   Filtration Is Complete: measurable Set of ae eq
-- statement:
--   The source theorem `MeasureTheory.Filtration.IsComplete.measurableSet_of_ae_eq` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/Filtration.lean#L418-L424

import Definitions.hex_18.hex_8b.Def_BrownianMotion_StochasticIntegral_Predictable_F002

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


variable {ι Ω : Type*} {m : MeasurableSpace Ω}


variable [Preorder ι] {𝓕 : Filtration ι m} {μ ν : Measure Ω}

theorem MeasureTheory.Filtration.IsComplete.measurableSet_of_ae_eq [𝓕.IsComplete μ] {s t : Set Ω} {i : ι}
    (ht : MeasurableSet[𝓕 i] t) (hst : s =ᵐ[μ] t) :
    MeasurableSet[𝓕 i] s := by sorry
