-- Prove2me | Theorems.hex_0d.hex_34.Thm_integral_predictableSeqTop_eq_neg_integral_bot
-- name    : integral_predictableSeqTop_eq_neg_integral_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:53.858678+00:00
-- url     : https://prove2.me/theorems/0d348728-8691-4eb1-af90-e9bfe680826c
-- title:
--   integral predictable Seq Top eq neg integral bot
-- statement:
--   The source theorem `integral_predictableSeqTop_eq_neg_integral_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L907-L922

import Definitions.hex_bb.hex_d2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F007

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

section Estimate

section equation5

end equation5

end Estimate

theorem integral_predictableSeqTop_eq_neg_integral_bot {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι]
    [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S : ι → Ω → ℝ}
    {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) (hstop : S ⊤ =ᵐ[P] 0) (n : ℕ) :
    ∫ ω, predictableSeqTop S 𝓕 P n ω ∂P = - ∫ ω, S ⊥ ω ∂P := by sorry
