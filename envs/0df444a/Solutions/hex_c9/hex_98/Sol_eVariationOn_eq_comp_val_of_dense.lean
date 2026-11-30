-- Prove2me | solution 1 for eVariationOn_eq_comp_val_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:18:12.242733+00:00
-- url     : https://prove2.me/submissions/9a017ccd-fd79-479d-8ef4-d3e3c0068a23

import Theorems.hex_2f.hex_8a.Thm_eVariationOn_eq_iSup_fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-!
# Variation of a function over a countable or dense set of points

The variation of a function over a set is an uncountable supremum, so it is not measurable in a
parameter for free. This file provides tools to compute it over a countable set of points instead.
Measurability of the variation of a family of functions is deduced from these tools in the file
`BrownianMotion.StochasticIntegral.VariationProcess`.

## Main results

* `eVariationOn_eq_iSup_fin`: the variation over `s` as a supremum over monotone tuples with values
  in `s`.

Which dense sets suffice to compute the variation depends on the regularity of the function, and
this file provides two independent sets of assumptions:

1. the first assumes **continuity** of the function together with **separability** of the domain —
  `eVariationOn_eq_comp_val_of_dense`;
2. the second assumes only **right-continuity** of the function, but requires the domain to be
  **second countable** — `eVariationOn_eq_comp_val_of_dense_Ioi`, together with the left-continuous
  counterpart `eVariationOn_eq_comp_val_of_dense_Iio`.

-/


open Filter Set TopologicalSpace
open scoped ENNReal Topology

variable {ι Ω E : Type*}

variable [LinearOrder ι] [PseudoEMetricSpace E]

variable [TopologicalSpace ι]


theorem solution [OrderTopology ι] {s : Set ι} {t : Set s}
    (ht : Dense t) {f : ι → E} (hf : ContinuousOn f s) :
    eVariationOn f s = eVariationOn f t := by
  refine le_antisymm ?_ (eVariationOn.mono f (Subtype.coe_image_subset s t))
  simp only [eVariationOn.eVariationOn_eq_strictMonoOn, iSup_le_iff, Sigma.forall, Subtype.forall,
    mem_Iic, and_imp]
  refine fun n u hsu hus ↦ ?_
  -- The main idea of the proof is to express this finite sum as the limit along a product filter.
  let F := pi (fun i ↦ 𝓝[t] (u (min i n)))
  let g : (ℕ → ι) → ℝ≥0∞ := (fun a ↦ ∑ i ∈ Finset.range n, edist (f (a (i + 1))) (f (a i)))
  have heval ⦃i⦄ (hi : i ≤ n) : Tendsto (fun a : ℕ → ι ↦ a i) F (𝓝[t] (u i)) := by
    nth_rw 2 [← min_eq_left hi]
    exact tendsto_eval_pi _ i
  have htend : Tendsto g F (𝓝 (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)))) := by
    suffices ∀ i ≤ n, Tendsto (fun a : ℕ → ι ↦ f (a i)) F (𝓝 (f (u i))) from
      tendsto_finsetSum _ fun i hi ↦ (this (i + 1) (Finset.mem_range.1 hi)).edist
        (this i (Finset.mem_range_le hi))
    refine fun i hi ↦ Tendsto.comp ?_ (heval hi)
    exact (hf (u i) (hus _ hi)).mono (Subtype.coe_image_subset s t)
  have (i : ℕ) : (𝓝[t] (u (min i n))).NeBot := by
    simpa [← mem_closure_iff_nhdsWithin_neBot, ← closure_image_closure continuous_subtype_val,
      ht.closure_eq] using subset_closure <| hus _ (min_le_right i n)
  refine le_of_tendsto htend ?_
  -- Eventually the approximants lie in `t` and stay strictly increasing along the partition.
  have hlt : ∀ᶠ c in F, StrictMonoOn c (Iic n) := by
    unfold StrictMonoOn
    refine (eventually_all_finite (finite_Iic n)).2 fun _ hi ↦
      (eventually_all_finite (finite_Iic n)).2 fun _ hj ↦ eventually_all.2 fun hij ↦ ?_
    refine Tendsto.eventually_lt ?_ ?_ (hsu hi hj hij)
    <;> exact tendsto_nhds_of_tendsto_nhdsWithin (heval (by assumption))
  have hmem : ∀ᶠ c in F, ∀ i ∈ Iic n, c i ∈ (t : Set ι) := (eventually_all_finite (finite_Iic n)).2
    fun i hi ↦ (tendsto_eval_pi _ i).eventually eventually_mem_nhdsWithin
  filter_upwards [hlt, hmem] with c hclt hcmem
  exact le_iSup_of_le ⟨n, c, hclt, hcmem⟩ le_rfl
