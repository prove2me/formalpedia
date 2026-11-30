-- Prove2me | solution 1 for ProbabilityTheory.ClassD.uniformIntegrable_u0027__p2m_03818afe8c2b
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:23:44.851128+00:00
-- url     : https://prove2.me/submissions/eddfb35c-9a41-45d7-9aba-7b7083697b60

import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003
import Mathlib.Tactic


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

theorem _root_.solution (hX : ClassD X 𝓕 P) : UniformIntegrable X 1 P  := by
  let T : ι → {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤} := fun i =>
    ⟨fun _ => (i : WithTop ι), isStoppingTime_const 𝓕 i, fun _ => WithTop.coe_ne_top⟩
  have h := hX.uniformIntegrable
  have e : ∀ i, stoppedValue X (T i).1 = X i := fun i => by
    funext ω; simp [stoppedValue, T]
  refine ⟨fun i => ?_, fun ε hε => ?_, ?_⟩
  · rw [← e i]; exact h.1 (T i)
  · obtain ⟨δ, hδ, hh⟩ := h.2.1 hε
    exact ⟨δ, hδ, fun i s hs hμ => by rw [← e i]; exact hh (T i) s hs hμ⟩
  · obtain ⟨C, hC⟩ := h.2.2
    exact ⟨C, fun i => by rw [← e i]; exact hC (T i)⟩


