-- Prove2me | Theorems.hex_22.hex_24.Thm_ProbabilityTheory_measurable_pair_limUnder_comap
-- name    : ProbabilityTheory.measurable_pair_limUnder_comap
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:55:52.933046+00:00
-- url     : https://prove2.me/theorems/2224dd44-00ab-4f01-a0f3-11d18905fac0
-- title:
--   Probability Theory: measurable pair lim Under comap
-- statement:
--   The source theorem `ProbabilityTheory.measurable_pair_limUnder_comap` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L188-L219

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

section aux

end aux


variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → E} {c : ℝ≥0∞}
  {U : Set T}

section IndicatorProcess

variable {A : Set Ω} [hE : Nonempty E]

end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

theorem _root_.ProbabilityTheory.measurable_pair_limUnder_comap {T : Type*} [PseudoEMetricSpace T]
    {X₁ X₂ : T → Ω → E} {T' : Set T} (hT'_dense : Dense T')
    (hX₁₂ : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X₁ i ω, X₂ j ω))
    (s t : T)
    (hX₁_tendsto : ∀ ω, ∃ x, Tendsto (fun t' : T' ↦ X₁ t' ω) (comap Subtype.val (𝓝 s)) (𝓝 x))
    (hX₂_tendsto : ∀ ω, ∃ x, Tendsto (fun t' : T' ↦ X₂ t' ω) (comap Subtype.val (𝓝 t)) (𝓝 x)) :
    Measurable[_, borel (E × E)] fun ω ↦
      (limUnder (comap Subtype.val (𝓝 s)) fun t' : T' ↦ X₁ t' ω,
        limUnder (comap Subtype.val (𝓝 t)) fun t' : T' ↦ X₂ t' ω) := by sorry
