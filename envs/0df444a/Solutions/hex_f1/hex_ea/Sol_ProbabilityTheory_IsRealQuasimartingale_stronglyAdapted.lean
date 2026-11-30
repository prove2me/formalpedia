-- Prove2me | solution 1 for ProbabilityTheory.IsRealQuasimartingale.stronglyAdapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:26:31.109075+00:00
-- url     : https://prove2.me/submissions/2796dc8b-c702-4058-876f-962ac907b9bf

import Definitions.hex_12.hex_de.Def_SourceProof_b01829cc98783c59a89aeb9c
import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/


open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

theorem solution (hX : IsRealQuasimartingale 𝓕 X μ) :
    StronglyAdapted 𝓕 X := by
  first
  | exact Prove2MeSourceProof.h_b01829cc98783c59a89aeb9c
  | apply Prove2MeSourceProof.h_b01829cc98783c59a89aeb9c <;> assumption
