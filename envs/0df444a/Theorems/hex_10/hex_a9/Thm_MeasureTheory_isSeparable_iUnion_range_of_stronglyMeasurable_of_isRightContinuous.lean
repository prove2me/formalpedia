-- Prove2me | Theorems.hex_10.hex_a9.Thm_MeasureTheory_isSeparable_iUnion_range_of_stronglyMeasurable_of_isRightContinuous
-- name    : MeasureTheory.isSeparable_iUnion_range_of_stronglyMeasurable_of_isRightContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:03:09.012917+00:00
-- url     : https://prove2.me/theorems/10a92f85-9f8b-5ac9-b089-772586e5341d
-- title:
--   Measure Theory: is Separable i Union range of strongly Measurable of is Right Continuous
-- statement:
--   The source theorem `MeasureTheory.isSeparable_iUnion_range_of_stronglyMeasurable_of_isRightContinuous` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StronglyMeasurablePath.lean#L83-L107

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Adapted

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

theorem MeasureTheory.isSeparable_iUnion_range_of_stronglyMeasurable_of_isRightContinuous
    {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [SecondCountableTopology ι]
    [OrderTopology ι] [MeasurableSpace Ω] [TopologicalSpace E] {X : ι → Ω → E}
    (hX : ∀ i, StronglyMeasurable (X i)) (hX_cont : ∀ ω, IsRightContinuous (X · ω)) :
    IsSeparable (⋃ t, Set.range (X t)) := by sorry
