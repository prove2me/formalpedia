-- Prove2me | Theorems.hex_3f.hex_21.Thm_Measurable_of_edist_eq_zero
-- name    : Measurable.of_edist_eq_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:28:34.76426+00:00
-- url     : https://prove2.me/theorems/3f21c113-1658-4b22-8198-126189b1b621
-- title:
--   Measurable: of edist eq zero
-- statement:
--   The source theorem `Measurable.of_edist_eq_zero` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L52-L58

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

theorem _root_.Measurable.of_edist_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hX : Measurable X)
    (h_eq_zero : ∀ ω, edist (Y ω) (X ω) = 0) :
    Measurable Y := by sorry
