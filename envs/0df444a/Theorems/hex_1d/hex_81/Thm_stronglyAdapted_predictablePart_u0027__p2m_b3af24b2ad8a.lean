-- Prove2me | Theorems.hex_1d.hex_81.Thm_stronglyAdapted_predictablePart_u0027__p2m_b3af24b2ad8a
-- name    : stronglyAdapted_predictablePart_u0027__p2m_b3af24b2ad8a
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:59:09.303966+00:00
-- url     : https://prove2.me/theorems/1d81a93a-6488-44ff-8cd7-35e38e0e26ec
-- title:
--   strongly Adapted predictable Part
-- statement:
--   The source theorem `stronglyAdapted_predictablePart'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L622-L628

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

theorem stronglyAdapted_predictablePart_u0027__p2m_b3af24b2ad8a {ι Ω E : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    StronglyAdapted 𝓕 (fun t ω ↦ predictablePart S 𝓕 P (succ t) ω) := by sorry
