-- Prove2me | Theorems.hex_3a.hex_88.Thm_ProbabilityTheory_IsRealQuasimartingale_measurable
-- name    : ProbabilityTheory.IsRealQuasimartingale.measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:19:03.755889+00:00
-- url     : https://prove2.me/theorems/3a88650d-dcf5-5458-a94a-cacc227be910
-- title:
--   Probability Theory Is Real Quasimartingale: measurable
-- statement:
--   The source theorem `ProbabilityTheory.IsRealQuasimartingale.measurable` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L52-L53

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

theorem ProbabilityTheory.IsRealQuasimartingale.measurable (hX : IsRealQuasimartingale 𝓕 X μ) (t : ι) :
    Measurable (X t) := by sorry
