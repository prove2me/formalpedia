-- Prove2me | solution 1 for MeasureTheory.StronglyAdapted.isStronglyPredictable_of_leftContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:19:59.709308+00:00
-- url     : https://prove2.me/submissions/9f9b5138-31d1-4f5f-8f63-ed01be796064

import Batteries.Tactic.OpenPrivate
import Definitions.hex_75.hex_0b.Def_BrownianMotion_StochasticIntegral_Predictable_F000_BM8fd8dc52
import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
open private roundDown roundDown_bot roundDown_lt_of_ne_bot roundDown_le_of_subset from Definitions.hex_75.hex_0b.Def_BrownianMotion_StochasticIntegral_Predictable_F000_BM8fd8dc52
open private isStronglyPredictable_roundDown from Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001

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

theorem solution (h_adap : StronglyAdapted 𝓕 X)
    (h_cont : ∀ ω a, ContinuousWithinAt (X · ω) (Iio a) a) :
    IsStronglyPredictable 𝓕 X := by
  obtain ⟨d, hd_count, hd_dense⟩ := exists_countable_dense ι
  let times n := Finset.image (enumerateCountable hd_count ⊥) (Finset.range n)
  rw [IsStronglyPredictable]
  apply stronglyMeasurable_of_tendsto atTop (f := fun n x ↦ X (roundDown (times n) x.1) x.2)
  · exact fun _ ↦ isStronglyPredictable_roundDown (by aesop)
  rw [tendsto_pi_nhds]
  intro ⟨i, ω⟩
  apply (h_cont ω i).insert.tendsto.comp
  simp_rw [Iio_insert, tendsto_nhdsWithin_iff]
  by_cases! hi_bot : i = ⊥
  · simp [hi_bot, roundDown_bot]
  refine ⟨?_, .of_forall <| fun _ ↦ le_of_lt <| roundDown_lt_of_ne_bot hi_bot⟩
  apply tendsto_atTop_isLUB
    (fun _ _ _ ↦ roundDown_le_of_subset <| Finset.image_subset_image (by aesop))
  apply (isLUB_congr _).mp (isLUB_Iio (a := i))
  ext j; simp_rw [mem_upperBounds, mem_Iio]
  constructor
  · intro hj k hk
    apply hj
    obtain ⟨y, rfl⟩ := mem_range.mp hk
    apply roundDown_lt_of_ne_bot hi_bot
  · intro hj k hk
    obtain ⟨r, hr_mem, hr_lt⟩ := hd_dense.exists_between hk
    obtain ⟨n, h_rn⟩ := mem_range.mp <| subset_range_enumerate hd_count ⊥ hr_mem
    trans roundDown (times (n + 1)) i
    · trans r
      · exact le_of_lt (by aesop)
      · apply Finset.le_max' _ _ (by aesop)
    · apply hj _ (by aesop)
