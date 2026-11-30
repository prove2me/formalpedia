-- Prove2me | solution 1 for ProbabilityTheory.ClassD.classDL
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:20:49.409786+00:00
-- url     : https://prove2.me/submissions/1598f3b6-082f-43df-8881-2a4b03f71c59

import Theorems.hex_27.hex_d3.Thm_MeasureTheory_UniformIntegrable_comp
import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003
import Definitions.hex_32.hex_52.Def_BrownianMotion_StochasticIntegral_ClassD_F004

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/


open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}



variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]


theorem solution {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} (hX : ClassD X 𝓕 P) :
    ClassDL X 𝓕 P := by
  let f (t : ι) : {T | IsStoppingTime 𝓕 T ∧ ∀ (ω : Ω), T ω ≤ t} →
      {T | IsStoppingTime 𝓕 T ∧ ∀ (ω : Ω), T ω ≠ ⊤} :=
    fun τ => ⟨τ, τ.2.1, fun ω => ne_of_lt
      (lt_of_le_of_lt (τ.2.2 ω) (WithTop.coe_lt_top t))⟩
  exact ⟨hX.1, fun t => hX.2.comp (f t)⟩
