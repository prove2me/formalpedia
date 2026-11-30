-- Prove2me | Theorems.hex_28.hex_1e.Thm_measurable_limUnder_BM8fd8dc52
-- name    : measurable_limUnder_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:41:00.77007+00:00
-- url     : https://prove2.me/theorems/281e4637-1260-4e55-9b65-8a3c2676bffd
-- title:
--   measurable lim Under
-- statement:
--   The source theorem `measurable_limUnder` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L35-L39

import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem measurable_limUnder_BM8fd8dc52 {ι X E : Type*} [MeasurableSpace X] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Countable ι] {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → X → E} [hE : Nonempty E] (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ limUnder l (f · x)) := by sorry
