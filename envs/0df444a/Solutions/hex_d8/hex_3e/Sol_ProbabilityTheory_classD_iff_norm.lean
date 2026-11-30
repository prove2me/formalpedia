-- Prove2me | solution 1 for ProbabilityTheory.classD_iff_norm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:50:26.741782+00:00
-- url     : https://prove2.me/submissions/d34a5cfb-6b2e-4396-bb3f-427681dba7b6

import Theorems.hex_27.hex_d3.Thm_MeasureTheory_UniformIntegrable_comp
import Theorems.hex_2c.hex_96.Thm_MeasureTheory_uniformIntegrable_iff_norm
import Theorems.hex_3e.hex_f4.Thm_ProbabilityTheory_classD_of_uniformIntegrable_bounded_stoppingTime
import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003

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

section Defs

variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

end Defs



variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}



variable [OrderBot ι] [MeasurableSpace ι]

variable [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι]

theorem solution [BorelSpace ι] (hX : IsStronglyProgressive 𝓕 X) :
    ClassD X 𝓕 P ↔ ClassD (fun t ω ↦ ‖X t ω‖) 𝓕 P := by
  let V := {T | IsStoppingTime 𝓕 T ∧ ∃ t : ι, ∀ ω, T ω ≤ t}
  let S := {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}
  let STbounded_neq_infinite (t : V) : S := ⟨t.1, ⟨t.2.1, fun ω ↦
    let ⟨c, hc⟩ := t.2.2; ne_top_of_le_ne_top WithTop.coe_ne_top (hc ω)⟩⟩
  let Y := fun t ω ↦ ‖X t ω‖
  refine ⟨fun h ↦ classD_of_uniformIntegrable_bounded_stoppingTime ?_ hX.norm,
    fun h ↦ classD_of_uniformIntegrable_bounded_stoppingTime ?_ hX⟩
  · simp_rw [stoppedValue_norm]
    rw [← uniformIntegrable_iff_norm]
    · exact h.uniformIntegrable.comp STbounded_neq_infinite
    · intro τ
      obtain ⟨t, ht⟩ := τ.property.2
      exact ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 ht).mono
        (𝓕.le' t)).aestronglyMeasurable
  · rw [uniformIntegrable_iff_norm]
    · have h_unif := h.uniformIntegrable
      simp_rw [stoppedValue_norm] at h_unif
      exact h_unif.comp STbounded_neq_infinite
    · intro τ
      obtain ⟨t, ht⟩ := τ.property.2
      exact ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 ht).mono
        (𝓕.le' t)).aestronglyMeasurable
