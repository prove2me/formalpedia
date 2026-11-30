-- Prove2me | Theorems.hex_48.hex_b7.Thm_MeasureTheory_nullMeasurable_generateFrom
-- name    : MeasureTheory.nullMeasurable_generateFrom
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:05:17.513325+00:00
-- url     : https://prove2.me/theorems/48b7dbb3-b976-584b-b1dc-fa60d0b8c3af
-- title:
--   Measure Theory: null Measurable generate From
-- statement:
--   The source theorem `MeasureTheory.nullMeasurable_generateFrom` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Measure/NullMeasurable.lean#L407-L411

import Definitions.hex_f8.hex_82.Def_BrownianMotion_Choquet_Capacity_F001
import Definitions.hex_f7.hex_09.Def_BrownianMotion_Choquet_Capacity_F002
import Definitions.hex_bd.hex_5a.Def_BrownianMotion_Choquet_Capacity_F003
import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Martingale.BorelCantelli

/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

/-!
# The debut of a set

The debut after `n` of a set `E ⊆ ι × Ω` is the random time `ω ↦ inf {t ≥ n | (t, ω) ∈ E}`.

## Main definitions

* `MeasureTheory.debut E n`: the debut of `E` after `n`.
* `MeasureTheory.ProgMeasurableSet E 𝓕`: the set `E` is progressively measurable for the
  filtration `𝓕`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.nullMeasurable_debut`: the debut of an analytic set is
  null-measurable with respect to any s-finite measure.
* `MeasureTheory.isStoppingTime_debut`: **debut theorem**. The debut of a progressively measurable
  set is a stopping time, for a filtration that is right-continuous and complete with respect to an
  s-finite measure.
* `MeasureTheory.IsStronglyProgressive.isStoppingTime_hittingAfter`: the hitting time of a
  measurable set by a progressively measurable process is a stopping time, under the same
  assumptions on the filtration.

## Implementation notes

We follow the implementation of hitting times in `Mathlib.Probability.Process.HittingTime`.
The debut has values in `WithTop ι`, ensuring that it is always well-defined.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/


open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

theorem MeasureTheory.nullMeasurable_generateFrom {α β : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {s : Set (Set β)} {f : α → β}
    (h : ∀ t ∈ s, NullMeasurableSet (f ⁻¹' t) μ) :
    @NullMeasurable _ _ _ (MeasurableSpace.generateFrom s) f μ := by sorry
