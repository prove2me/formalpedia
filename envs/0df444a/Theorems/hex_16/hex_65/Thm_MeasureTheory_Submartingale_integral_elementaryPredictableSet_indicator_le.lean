-- Prove2me | Theorems.hex_16.hex_65.Thm_MeasureTheory_Submartingale_integral_elementaryPredictableSet_indicator_le
-- name    : MeasureTheory.Submartingale.integral_elementaryPredictableSet_indicator_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:51:01.086708+00:00
-- url     : https://prove2.me/theorems/16657c71-ca16-597a-8256-37987f29c2dd
-- title:
--   Measure Theory Submartingale: integral elementary Predictable Set indicator le
-- statement:
--   The source theorem `MeasureTheory.Submartingale.integral_elementaryPredictableSet_indicator_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L178-L187

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Definitions.hex_dc.hex_da.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F008
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Notation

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

theorem MeasureTheory.Submartingale.integral_elementaryPredictableSet_indicator_le
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) (S : ElementaryPredictableSet 𝓕)
    (t : ι) :
    μ[(S.indicator (1 : ℝ) ● X) t] ≤ μ[X t] - μ[X ⊥] := by sorry
