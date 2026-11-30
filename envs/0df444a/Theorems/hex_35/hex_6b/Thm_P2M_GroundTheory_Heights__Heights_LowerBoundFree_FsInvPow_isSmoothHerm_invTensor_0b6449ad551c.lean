-- Prove2me | Theorems.hex_35.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_invTensor_0b6449ad551c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_invTensor_0b6449ad551c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:29:14.166815+00:00
-- url     : https://prove2.me/theorems/356b536e-1c58-4530-a9a8-8bdd7517bb58
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow is Smooth Herm inv Tensor 0b6449ad551c: P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow is Smooth Herm inv Tensor 0b6449
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow is Smooth Herm inv Tensor 0b6449ad551c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow is Smooth Herm inv Tensor 0b6449ad551c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L37-L39

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_invTensor_0b6449ad551c : IsSmoothHerm (invTensor ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FsInvPow».«isSmoothHerm_invTensor» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_invTensor_0b6449ad551c
