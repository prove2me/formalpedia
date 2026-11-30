-- Prove2me | solution 1 for martingale_martingalePart_mesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:10:29.907605+00:00
-- url     : https://prove2.me/submissions/78e47b00-ad2b-4811-a5a4-8153e452818d

import Definitions.hex_73.hex_c2.Def_SourceProof_80f9575c9e2b2adf04cb2f96
import Definitions.hex_cf.hex_0e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F006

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


theorem solution {ι Ω E : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
    (hS_adapted : StronglyAdapted 𝓕 S) (hS_int : ∀ t, Integrable (S t) P) (n : ℕ) :
    Martingale (martingalePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P) (meshFiltration 𝓕 n) P := by
  first
  | exact Prove2MeSourceProof.h_80f9575c9e2b2adf04cb2f96
  | apply Prove2MeSourceProof.h_80f9575c9e2b2adf04cb2f96 <;> assumption
