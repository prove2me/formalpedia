-- Prove2me | Theorems.hex_2f.hex_8a.Thm_eVariationOn_eq_iSup_fin
-- name    : eVariationOn_eq_iSup_fin
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:31:09.67125+00:00
-- url     : https://prove2.me/theorems/2f8aa7c1-6ac3-4de1-b700-70559b71893a
-- title:
--   e Variation On eq i Sup fin
-- statement:
--   The source theorem `eVariationOn_eq_iSup_fin` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/EVariationOn.lean#L44-L64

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

theorem eVariationOn_eq_iSup_fin {s : Set ι} (X : ι → E) :
    eVariationOn X s = ⨆ (n : ℕ) (p : {u : Fin (n + 1) → ι // Monotone u ∧ ∀ i, u i ∈ s}),
      ∑ i : Fin n, edist (X (p.1 i.succ)) (X (p.1 i.castSucc)) := by sorry
