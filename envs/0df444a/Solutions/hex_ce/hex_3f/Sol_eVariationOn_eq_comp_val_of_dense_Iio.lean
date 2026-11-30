-- Prove2me | solution 1 for eVariationOn_eq_comp_val_of_dense_Iio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:32:08.038045+00:00
-- url     : https://prove2.me/submissions/32b360d3-f068-4fc0-bf13-571ba93db189

import Theorems.hex_9d.hex_2c.Thm_eVariationOn_eq_comp_val_of_dense_Ioi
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

section Separable

end Separable


theorem solution [OrderTopology ι] {s : Set ι} {t : Set s}
    (ht : Dense t) (hts : {x : s | 𝓝[<] x = ⊥} ⊆ t) {f : ι → E}
    (hf : ∀ x ∈ s, ContinuousWithinAt f (s ∩ Iio x) x) :
    eVariationOn f s = eVariationOn f t := by
  rw [← eVariationOn.comp_ofDual, ← eVariationOn.comp_ofDual f t,
    eVariationOn_eq_comp_val_of_dense_Ioi (s := OrderDual.ofDual ⁻¹' s)
    (f := f ∘ OrderDual.ofDual) ht hts hf]
  congr
