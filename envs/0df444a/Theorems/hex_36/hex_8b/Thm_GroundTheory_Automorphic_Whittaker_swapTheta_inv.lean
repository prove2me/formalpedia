-- Prove2me | Theorems.hex_36.hex_8b.Thm_GroundTheory_Automorphic_Whittaker_swapTheta_inv
-- name    : GroundTheory.Automorphic.Whittaker.swapTheta_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:07:43.966923+00:00
-- url     : https://prove2.me/theorems/368b998c-33d7-4374-9126-a5b263a8c0ab
-- title:
--   Whittaker: swap Theta inv
-- statement:
--   The Whittaker construction uses the swap Theta inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/WhittakerDistribution.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/WhittakerDistribution.lean#L70-L71

import Mathlib
import Definitions.hex_8f.hex_c9.Def_GroundTheory_AutomorphicForms_WhittakerLSpace
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_18.hex_58.Def_GroundTheory_AutomorphicForms_WhittakerCells
import Definitions.hex_10.hex_fd.Def_GroundTheory_AutomorphicForms_WhittakerRelevance
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Set Topology MulAction Matrix DoubleCoset ValuativeRel
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] {n : ℕ}
attribute [local instance] biAction
variable (ψ₀ : AddChar F ℂ)
omit ψ₀

theorem GroundTheory.Automorphic.Whittaker.swapTheta_inv (h : NN F n) : swapTheta h⁻¹ = (swapTheta h)⁻¹ := by sorry
