-- Prove2me | Theorems.hex_45.hex_65.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_fsMulti_0bec533476d0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_fsMulti_0bec533476d0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:13:54.397547+00:00
-- url     : https://prove2.me/theorems/4565ff2d-455c-4762-a988-5cfcc33b17ce
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow is Smooth Herm fs Multi 0bec533476d0: P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow is Smooth Herm fs Multi 0bec533476
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow is Smooth Herm fs Multi 0bec533476d0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow is Smooth Herm fs Multi 0bec533476d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L30-L32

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_fsMulti_0bec533476d0 : IsSmoothHerm (GroundTheory.Heights₂.Heights.fsMulti ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FsInvPow».«isSmoothHerm_fsMulti» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_fsMulti_0bec533476d0
