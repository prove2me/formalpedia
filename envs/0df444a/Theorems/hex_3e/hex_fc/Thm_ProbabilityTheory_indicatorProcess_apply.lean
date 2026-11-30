-- Prove2me | Theorems.hex_3e.hex_fc.Thm_ProbabilityTheory_indicatorProcess_apply
-- name    : ProbabilityTheory.indicatorProcess_apply
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:34:53.766872+00:00
-- url     : https://prove2.me/theorems/3efc948c-49ac-52e7-b745-9062b5158aa0
-- title:
--   Probability Theory: indicator Process apply
-- statement:
--   The source theorem `ProbabilityTheory.indicatorProcess_apply` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L107-L111

import Definitions.hex_74.hex_0f.Def_BrownianMotion_Continuity_LimitModification_F000_BM8fd8dc52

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

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → E} {c : ℝ≥0∞}
  {U : Set T}



variable {A : Set Ω} [hE : Nonempty E]

@[simp]
theorem ProbabilityTheory.indicatorProcess_apply (X : T → Ω → E) (A : Set Ω) (t : T) (ω : Ω)
    [Decidable (ω ∈ A)] :
    indicatorProcess X A t ω = if ω ∈ A then X t ω else hE.some := by sorry
