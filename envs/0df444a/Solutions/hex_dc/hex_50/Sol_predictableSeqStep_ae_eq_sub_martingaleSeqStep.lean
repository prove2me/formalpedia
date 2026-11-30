-- Prove2me | solution 1 for predictableSeqStep_ae_eq_sub_martingaleSeqStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:11:13.828878+00:00
-- url     : https://prove2.me/submissions/fc0998ea-686c-4015-b537-5e900dec11ce

import Definitions.hex_97.hex_74.Def_SourceProof_1db8d7749baa865cab8e6e33
import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012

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

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.


theorem solution {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
    [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) {n : ℕ} {t : ι} (ht : t ∈ mesh ι n) :
    predictableSeqStep P S 𝓕 n t =ᵐ[P] S t - martingaleSeqStep P S 𝓕 n t := by
  first
  | exact Prove2MeSourceProof.h_1db8d7749baa865cab8e6e33
  | apply Prove2MeSourceProof.h_1db8d7749baa865cab8e6e33 <;> assumption
