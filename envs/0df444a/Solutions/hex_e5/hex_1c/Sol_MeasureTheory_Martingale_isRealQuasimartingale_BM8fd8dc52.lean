-- Prove2me | solution 1 for MeasureTheory.Martingale.isRealQuasimartingale_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:35:56.340139+00:00
-- url     : https://prove2.me/submissions/84919581-921f-4e7e-b9d3-8868e00badb8

import Theorems.hex_9e.hex_94.Thm_MeasureTheory_Martingale_integral_elementaryPredictableSet_indicator_eq_zero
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

/-! ### Martingales and submartingales are quasimartingales -/

theorem solution [SigmaFiniteFiltration μ 𝓕]
    (hX : Martingale X 𝓕 μ) :
    IsRealQuasimartingale 𝓕 X μ :=
  ⟨hX.stronglyAdapted.adapted, hX.integrable,
    fun t ↦ ⟨0, fun S ↦ (hX.integral_elementaryPredictableSet_indicator_eq_zero S t).le⟩⟩
