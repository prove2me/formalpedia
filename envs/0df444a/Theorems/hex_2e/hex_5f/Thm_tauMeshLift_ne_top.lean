-- Prove2me | Theorems.hex_2e.hex_5f.Thm_tauMeshLift_ne_top
-- name    : tauMeshLift_ne_top
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:59:00.81305+00:00
-- url     : https://prove2.me/theorems/2e5f5011-d589-57f8-a082-d50399ee7967
-- title:
--   tau Mesh Lift ne top
-- statement:
--   The source theorem `tauMeshLift_ne_top` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L864-L869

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

@[simp]
theorem tauMeshLift_ne_top {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) (ω : Ω) :
    tauMeshLift S 𝓕 P n c ω ≠ ⊤ := by sorry
