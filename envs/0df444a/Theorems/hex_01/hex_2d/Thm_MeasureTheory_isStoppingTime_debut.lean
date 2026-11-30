-- Prove2me | Theorems.hex_01.hex_2d.Thm_MeasureTheory_isStoppingTime_debut
-- name    : MeasureTheory.isStoppingTime_debut
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:03:14.499744+00:00
-- url     : https://prove2.me/theorems/012daa36-7bc4-468a-8dde-8c66d5a896dd
-- title:
--   Measure Theory: is Stopping Time debut
-- statement:
--   The source theorem `MeasureTheory.isStoppingTime_debut` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L399-L476

import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002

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

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}



section Inequalities

variable [ConditionallyCompleteLinearOrder ι] {E : Set (ι × Ω)} {n t : ι} {ω : Ω}

end Inequalities

-- TODO: change the name to reflect the `IsStronglyProgressive` new name

theorem MeasureTheory.isStoppingTime_debut [MeasurableSpace ι] [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [PolishSpace ι] [BorelSpace ι]
    (P : Measure Ω) [SFinite P]
    {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {E : Set (ι × Ω)} (hE : ProgMeasurableSet E 𝓕) (n : ι) :
    IsStoppingTime 𝓕 (debut E n) := by sorry
