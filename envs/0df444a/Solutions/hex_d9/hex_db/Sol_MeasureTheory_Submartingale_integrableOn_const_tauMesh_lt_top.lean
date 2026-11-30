-- Prove2me | solution 1 for MeasureTheory.Submartingale.integrableOn_const_tauMesh_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:05:46.360182+00:00
-- url     : https://prove2.me/submissions/41a7c82b-fc58-4863-a636-dbf89ef70b1c

import Definitions.hex_1a.hex_ab.Def_SourceProof_2edd6efb995ae978b42b37f2
import Definitions.hex_85.hex_1e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F009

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


theorem solution {ι Ω : Type*}
    [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
    (hs : Submartingale S 𝓕 P) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun _ : Ω => c) {ω | tauMesh S 𝓕 P n c ω < (⊤ : mesh ι n)} P := by
  first
  | exact Prove2MeSourceProof.h_2edd6efb995ae978b42b37f2
  | apply Prove2MeSourceProof.h_2edd6efb995ae978b42b37f2 <;> assumption
