-- Prove2me | Theorems.hex_17.hex_15.Thm_MeasureTheory_Submartingale_integrable_stoppedValue_tauMesh
-- name    : MeasureTheory.Submartingale.integrable_stoppedValue_tauMesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:53:16.089687+00:00
-- url     : https://prove2.me/theorems/1715b301-e4f7-40c7-b67b-907abfd0b09f
-- title:
--   Measure Theory Submartingale: integrable stopped Value tau Mesh
-- statement:
--   The source theorem `MeasureTheory.Submartingale.integrable_stoppedValue_tauMesh` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L691-L700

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

theorem MeasureTheory.Submartingale.integrable_stoppedValue_tauMesh {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} (hs : Submartingale S 𝓕 P) (n : ℕ)
    (c : ℝ) :
    Integrable (stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n c)) P := by sorry
