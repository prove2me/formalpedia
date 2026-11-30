-- Prove2me | solution 1 for ProbabilityTheory.measurable_pair_indicatorProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:45:50.278819+00:00
-- url     : https://prove2.me/submissions/c7ef7ba0-2727-43e2-b697-581baf88cb80

import Definitions.hex_46.hex_03.Def_SourceProof_8654dcfda69bf63d243ff820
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

theorem solution {T₁ T₂ : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {X₁ : T₁ → Ω → E} {X₂ : T₂ → Ω → E}
    (hX₁ : ∀ t, Measurable (X₁ t)) (hX₂ : ∀ t, Measurable (X₂ t))
    (hX₁₂ : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X₁ i ω, X₂ j ω))
    {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (s : T₁) (t : T₂) :
    Measurable[_, borel (E × E)]
      (fun ω ↦ (indicatorProcess X₁ A₁ s ω, indicatorProcess X₂ A₂ t ω)) := by
  first
  | exact Prove2MeSourceProof.h_8654dcfda69bf63d243ff820
  | apply Prove2MeSourceProof.h_8654dcfda69bf63d243ff820 <;> assumption
