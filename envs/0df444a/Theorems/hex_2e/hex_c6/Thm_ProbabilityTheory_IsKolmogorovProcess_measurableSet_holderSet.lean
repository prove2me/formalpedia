-- Prove2me | Theorems.hex_2e.hex_c6.Thm_ProbabilityTheory_IsKolmogorovProcess_measurableSet_holderSet
-- name    : ProbabilityTheory.IsKolmogorovProcess.measurableSet_holderSet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:17:11.741201+00:00
-- url     : https://prove2.me/theorems/2ec65963-a151-4432-8a20-f03d00cf709f
-- title:
--   Probability Theory Is Kolmogorov Process: measurable Set holder Set
-- statement:
--   The source theorem `ProbabilityTheory.IsKolmogorovProcess.measurableSet_holderSet` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L308-L331

import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52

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

theorem ProbabilityTheory.IsKolmogorovProcess.measurableSet_holderSet
    (hX : IsKolmogorovProcess X P p q M) {T' : Set T} (hT' : T'.Countable) :
    MeasurableSet (holderSet X T' p β U) := by sorry
