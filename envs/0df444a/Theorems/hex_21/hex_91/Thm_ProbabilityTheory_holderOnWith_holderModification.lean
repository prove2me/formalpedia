-- Prove2me | Theorems.hex_21.hex_91.Thm_ProbabilityTheory_holderOnWith_holderModification
-- name    : ProbabilityTheory.holderOnWith_holderModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:35:42.681811+00:00
-- url     : https://prove2.me/theorems/2191c36b-d407-4ff8-80ab-5332a5507875
-- title:
--   Probability Theory: holder On With holder Modification
-- statement:
--   The source theorem `ProbabilityTheory.holderOnWith_holderModification` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L493-L519

import Definitions.hex_1f.hex_9e.Def_BrownianMotion_Continuity_KolmogorovChentsov_F001_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

omit [MeasurableSpace E] [BorelSpace E] in
theorem ProbabilityTheory.holderOnWith_holderModification
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M) (hβ_pos : 0 < β) (ω : Ω) :
    ∃ C : ℝ≥0, HolderOnWith C β (holderModification X β p U · ω) U := by sorry
