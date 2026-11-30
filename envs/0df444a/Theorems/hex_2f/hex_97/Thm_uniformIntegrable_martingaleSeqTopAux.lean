-- Prove2me | Theorems.hex_2f.hex_97.Thm_uniformIntegrable_martingaleSeqTopAux
-- name    : uniformIntegrable_martingaleSeqTopAux
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:08:06.291278+00:00
-- url     : https://prove2.me/theorems/2f9738e8-43a4-459e-84fa-de589b69af42
-- title:
--   uniform Integrable martingale Seq Top Aux
-- statement:
--   The source theorem `uniformIntegrable_martingaleSeqTopAux` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1139-L1149

import Definitions.hex_ca.hex_f7.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F008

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

theorem uniformIntegrable_martingaleSeqTopAux {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ}
    {𝓕 : Filtration ι mΩ} (hs : Submartingale S 𝓕 P)
    (hd : UniformIntegrable (fun (τ : {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ (∀ ω, T ω ≠ ⊤) ∧
      (Set.range T).Countable}) ↦ stoppedValue S τ.1) 1 P) (hstop : S ⊤ =ᵐ[P] 0) :
    UniformIntegrable (martingaleSeqTop S 𝓕 P) 1 P := by sorry
