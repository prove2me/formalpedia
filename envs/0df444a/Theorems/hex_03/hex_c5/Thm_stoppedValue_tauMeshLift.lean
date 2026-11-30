-- Prove2me | Theorems.hex_03.hex_c5.Thm_stoppedValue_tauMeshLift
-- name    : stoppedValue_tauMeshLift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:59:03.990418+00:00
-- url     : https://prove2.me/theorems/03c58fda-63be-4782-8679-87ce6d67fdfb
-- title:
--   stopped Value tau Mesh Lift
-- statement:
--   The source theorem `stoppedValue_tauMeshLift` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L871-L876

import Definitions.hex_ba.hex_00.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F010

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

theorem stoppedValue_tauMeshLift {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) :
    stoppedValue S (tauMeshLift S 𝓕 P n c) =
      stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n c) := by sorry
