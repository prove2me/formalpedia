-- Prove2me | solution 1 for ProbabilityTheory.hasStronglyMeasurableSupProcess_const
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:41:01.574411+00:00
-- url     : https://prove2.me/submissions/7590179b-1884-48bc-9005-d0781f27166d

import Definitions.hex_fc.hex_e2.Def_BrownianMotion_StochasticIntegral_ClassD_F000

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

theorem solution [LinearOrder ι] [MeasurableSpace ι] (c : E) :
    HasStronglyMeasurableSupProcess (fun _ _ ↦ c : ι → Ω → E) (mΩ := mΩ) := by
  unfold HasStronglyMeasurableSupProcess
  have h : (fun (p : ι × Ω) ↦ ⨆ s ≤ p.1, ‖c‖ₑ) =
      (fun _ : ι × Ω ↦ ‖c‖ₑ) := by
    funext p
    apply le_antisymm
    · exact iSup_le fun _ ↦ iSup_le fun _ ↦ le_rfl
    · exact le_iSup_of_le p.1 (le_iSup_of_le le_rfl le_rfl)
  rw [h]
  exact stronglyMeasurable_const
