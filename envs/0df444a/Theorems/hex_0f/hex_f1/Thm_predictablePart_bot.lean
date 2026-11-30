-- Prove2me | Theorems.hex_0f.hex_f1.Thm_predictablePart_bot
-- name    : predictablePart_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:51:34.179428+00:00
-- url     : https://prove2.me/theorems/0ff1f443-a30f-41a2-802b-8a79c0d84549
-- title:
--   predictable Part bot
-- statement:
--   The source theorem `predictablePart_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L266-L271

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

@[simp]
theorem predictablePart_bot {ι Ω E : Type*} [Preorder ι] [LocallyFiniteOrder ι] [OrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    predictablePart S 𝓕 P ⊥ = 0 := by sorry
