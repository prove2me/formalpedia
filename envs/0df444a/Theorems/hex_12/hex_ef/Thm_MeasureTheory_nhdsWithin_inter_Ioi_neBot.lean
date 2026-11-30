-- Prove2me | Theorems.hex_12.hex_ef.Thm_MeasureTheory_nhdsWithin_inter_Ioi_neBot
-- name    : MeasureTheory.nhdsWithin_inter_Ioi_neBot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:05:31.594536+00:00
-- url     : https://prove2.me/theorems/12efe081-160a-4633-8309-f13fcae348c4
-- title:
--   Measure Theory: nhds Within inter Ioi ne Bot
-- statement:
--   The source theorem `MeasureTheory.nhdsWithin_inter_Ioi_neBot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StronglyMeasurablePath.lean#L72-L81

import Definitions.hex_54.hex_a8.Def_BrownianMotion_Auxiliary_StronglyMeasurablePath_F000

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Strong measurability of the path map of a right-continuous process

A process `X : ι → Ω → E` can be seen as a path-valued random variable `Ω → (ι → E)`, where
`ι → E` carries the product topology. We show that if each `X i` is strongly measurable and
every path `X · ω` is right-continuous, then that path map is strongly measurable.

## Main results

* `stronglyMeasurable_path_of_isRightContinuous`: the path map of a right-continuous process
  with strongly measurable marginals is strongly measurable.
* `MeasureTheory.StronglyAdapted.stronglyMeasurable_path`: the same statement for a strongly
  adapted process with right-continuous paths.

-/


open Filter Function Set TopologicalSpace
open scoped Topology

open MeasureTheory

section PathApprox

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [MeasurableSpace E] [PseudoEMetricSpace E] [OpensMeasurableSpace E] [AddCommMonoid E]
  {X : ι → Ω → E} {e : ℕ → E} {s : Finset ι} {n : ℕ}

end PathApprox

theorem MeasureTheory.nhdsWithin_inter_Ioi_neBot {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι]
    {d : Set ι} (hd : Dense d) {i : ι} (hi : (𝓝[>] i).NeBot) :
    (𝓝[d ∩ Set.Ioi i] i).NeBot := by sorry
