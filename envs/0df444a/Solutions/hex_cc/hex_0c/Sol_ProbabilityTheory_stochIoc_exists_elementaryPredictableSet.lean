-- Prove2me | solution 1 for ProbabilityTheory.stochIoc.exists_elementaryPredictableSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:27:43.528242+00:00
-- url     : https://prove2.me/submissions/23852f5b-570d-459c-805f-b34fd1e6bd5d

import Theorems.hex_84.hex_c8.Thm_ProbabilityTheory_stochIoc_eq_iUnion
import Theorems.hex_0b.hex_ab.Thm_ProbabilityTheory_stochIoc_measurableSet_slice
import Definitions.hex_e9.hex_15.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F000_BM8fd8dc52
import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000
import Definitions.hex_b3.hex_73.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F002

/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/

/-!
# Stochastic intervals

This file defines the **stochastic intervals** `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`,
`]]σ,τ[[` and the graph `[[σ]]` (blueprint `def:stochasticInterval`), and proves
that `]]σ,τ]]` is an `ElementaryPredictableSet` for bounded stopping times on `ℕ`
(blueprint `lem:elementaryPredictableSet_stochasticInterval`, issue
<https://github.com/RemyDegenne/brownian-motion/issues/440>).

For `σ, τ : Ω → T ∪ {∞}` (modelled as `Ω → WithTop ι`) over a time domain `ι`, a
stochastic interval is the subset of `ι × Ω` cut out by comparing the time
coordinate with `σ` and `τ`. Note these are subsets of `ι × Ω`, *not* of
`WithTop ι × Ω` — the time coordinate is a genuine time.

## Main definitions

* `stochIcc`, `stochIco`, `stochIoc`, `stochIoo` — the four
  stochastic intervals `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`, `]]σ,τ[[`.
* `stochGraph` — the graph `[[σ]] = {(t, ω) | t = σ ω}`.

## Main results

* `stochIoc.exists_elementaryPredictableSet` — for stopping times `σ, τ` with
  `τ` bounded by `n` on `ℕ`, the interval `]]σ,τ]]` is an `ElementaryPredictableSet`.
  It decomposes as the finite disjoint union `⋃_{i < n} (i, i+1] × {σ ≤ i < τ}`
  of predictable rectangles, which is exactly the data of an
  `ElementaryPredictableSet`. Only `τ` need be bounded (not `σ`).
-/


open MeasureTheory Set

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Stochastic intervals (general time domain) -/

section Defs
variable [Preorder ι]

end Defs

/-! ### `]]σ,τ]]` on `ℕ`: an elementary predictable set

The blueprint decomposition `]]σ,τ]] = ⋃ₖ (k-1, k] × {σ ≤ k-1 < τ}`. We index by
the *left* endpoint `i = k - 1`, so the building blocks are
`(i, i+1] × {σ ≤ i < τ}` for `i : ℕ`. -/

open ProbabilityTheory.stochIoc

variable {𝓕 : Filtration ℕ mΩ} {σ τ : Ω → ℕ∞}

-- TODO: turn `ElementaryPredictableSet` into a predicate?


theorem solution (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    {n : ℕ} (hτn : ∀ ω, τ ω ≤ n) :
    ∃ S : ElementaryPredictableSet 𝓕, (S : Set (ℕ × Ω)) = stochIoc σ τ := by
  refine ⟨{
    setBot := ∅
    I := (Finset.range n).image (fun i ↦ (i, i + 1))
    set := fun p ↦ {ω | σ ω ≤ (p.1 : ℕ∞) ∧ (p.1 : ℕ∞) < τ ω}
    le_of_mem_I p hp := ?_
    measurableSet_setBot := @MeasurableSet.empty _ (𝓕 ⊥)
    measurableSet_set p hp := ?_
    pairwiseDisjoint p hp q hq hpq := ?_ }, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact Nat.le_succ i
  · simp only [Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact measurableSet_slice hσ hτ i
  · simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hp hq
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨j, _, rfl⟩ := hq
    have hij : i ≠ j := fun h ↦ hpq (by rw [h])
    apply Set.disjoint_left.mpr
    rintro ⟨t, ω⟩ ht ht'
    simp only [Set.mem_prod, Set.mem_Ioc] at ht ht'
    lia
  · rw [ElementaryPredictableSet.toSet]
    simp only [Set.prod_empty, Set.empty_union]
    rw [Finset.set_biUnion_finset_image, eq_iUnion σ τ]
    ext ⟨t, ω⟩
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_prod, Set.mem_Ioc, Set.mem_ofPred_eq]
    constructor
    · grind
    · rintro ⟨i, ht, hσi, hiτ⟩
      refine ⟨i, ?_, ht, hσi, hiτ⟩
      suffices (i : ℕ∞) < n by norm_cast at this
      grind
