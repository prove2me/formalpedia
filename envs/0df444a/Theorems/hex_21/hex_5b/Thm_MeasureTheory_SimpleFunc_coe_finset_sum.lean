-- Prove2me | Theorems.hex_21.hex_5b.Thm_MeasureTheory_SimpleFunc_coe_finset_sum
-- name    : MeasureTheory.SimpleFunc.coe_finset_sum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:47:08.092619+00:00
-- url     : https://prove2.me/theorems/215b70c8-02d1-4a5f-bdff-68e0bd1ddfeb
-- title:
--   Measure Theory Simple Func: coe finset sum
-- statement:
--   The source theorem `MeasureTheory.SimpleFunc.coe_finset_sum` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StronglyMeasurablePath.lean#L33-L39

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

theorem MeasureTheory.SimpleFunc.coe_finset_sum {α β γ : Type*} {_ : MeasurableSpace α} [AddCommMonoid β]
    (f : γ → SimpleFunc α β) (s : Finset γ) :
    ⇑(∑ t ∈ s, f t) = ∑ t ∈ s, ⇑(f t) := by sorry
