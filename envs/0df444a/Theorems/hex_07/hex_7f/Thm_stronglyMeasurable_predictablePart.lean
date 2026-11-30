-- Prove2me | Theorems.hex_07.hex_7f.Thm_stronglyMeasurable_predictablePart
-- name    : stronglyMeasurable_predictablePart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:59:15.839865+00:00
-- url     : https://prove2.me/theorems/077fd870-1e09-44f7-999d-e20f668931fc
-- title:
--   strongly Measurable predictable Part
-- statement:
--   The source theorem `stronglyMeasurable_predictablePart` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L613-L620

import Definitions.hex_ef.hex_b4.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F005

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

theorem stronglyMeasurable_predictablePart {ι Ω E : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [PredOrder ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (t : ι) :
    StronglyMeasurable[𝓕 t] (predictablePart S 𝓕 P t) := by sorry
