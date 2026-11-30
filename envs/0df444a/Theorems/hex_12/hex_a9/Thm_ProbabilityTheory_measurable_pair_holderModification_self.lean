-- Prove2me | Theorems.hex_12.hex_a9.Thm_ProbabilityTheory_measurable_pair_holderModification_self
-- name    : ProbabilityTheory.measurable_pair_holderModification_self
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:56:03.286983+00:00
-- url     : https://prove2.me/theorems/12a90b21-9bd5-4d34-9f07-85efc163e83b
-- title:
--   Probability Theory: measurable pair holder Modification self
-- statement:
--   The source theorem `ProbabilityTheory.measurable_pair_holderModification_self` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L559-L567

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

theorem ProbabilityTheory.measurable_pair_holderModification_self
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    (s t : T) :
    Measurable[_, borel (E × E)]
      (fun ω ↦ (holderModification X β p U s ω, holderModification X β p U t ω)) := by sorry
