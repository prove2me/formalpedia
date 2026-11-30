-- Prove2me | Theorems.hex_1e.hex_71.Thm_ProbabilityTheory_measurable_pair_holderModification
-- name    : ProbabilityTheory.measurable_pair_holderModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:56:14.24154+00:00
-- url     : https://prove2.me/theorems/1e715b4f-f74d-4d16-920d-a6e304701b1b
-- title:
--   Probability Theory: measurable pair holder Modification
-- statement:
--   The source theorem `ProbabilityTheory.measurable_pair_holderModification` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L537-L557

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

theorem ProbabilityTheory.measurable_pair_holderModification
    {U₁ U₂ : Set T} [DecidablePred (· ∈ U₁)] [DecidablePred (· ∈ U₂)]
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {X₁ X₂ : T → Ω → E} {c₁ c₂ : ℝ≥0∞} {p₁ p₂ q₁ q₂ d₁ d₂ : ℝ} {M₁ M₂ β₁ β₂ : ℝ≥0}
    (hT₁ : HasCoveringExponent U₁ c₁ d₁)
    (hT₂ : HasCoveringExponent U₂ c₂ d₂)
    (hX₁ : IsKolmogorovProcess X₁ P p₁ q₁ M₁)
    (hX₂ : IsKolmogorovProcess X₂ P p₂ q₂ M₂)
    (hc₁ : c₁ ≠ ∞) (hc₂ : c₂ ≠ ∞)
    (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hdq₁_lt : d₁ < q₁) (hdq₂_lt : d₂ < q₂)
    (hβ₁_pos : 0 < β₁) (hβ₂_pos : 0 < β₂)
    (hβ₁_lt : β₁ < (q₁ - d₁) / p₁) (hβ₂_lt : β₂ < (q₂ - d₂) / p₂)
    (hX₁₂ : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X₁ i ω, X₂ j ω))
    (s t : T) :
    Measurable[_, borel (E × E)]
      (fun ω ↦ (holderModification X₁ β₁ p₁ U₁ s ω, holderModification X₂ β₂ p₂ U₂ t ω)) := by sorry
