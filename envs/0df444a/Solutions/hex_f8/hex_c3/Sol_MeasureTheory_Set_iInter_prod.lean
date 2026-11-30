-- Prove2me | solution 1 for MeasureTheory.Set.iInter_prod
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:23:17.267297+00:00
-- url     : https://prove2.me/submissions/7b7e99fc-478a-4377-8fe3-52038803722f

import Definitions.hex_d9.hex_a4.Def_BrownianMotion_StochasticIntegral_PredictableTime_F001


/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

open ProbabilityTheory ENNReal Filter
open scoped Topology

open MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}
theorem solution {α β ι : Type*} {s : Set α} {t : ι → Set β} [hι : Nonempty ι] :
    (⋂ (i : ι), t i) ×ˢ s = ⋂ (i : ι), t i ×ˢ s := by
  ext
  simp only [Set.mem_prod, Set.mem_iInter]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2⟩, fun h ↦ ⟨fun i ↦ (h i).1, (h Classical.ofNonempty).2⟩⟩
