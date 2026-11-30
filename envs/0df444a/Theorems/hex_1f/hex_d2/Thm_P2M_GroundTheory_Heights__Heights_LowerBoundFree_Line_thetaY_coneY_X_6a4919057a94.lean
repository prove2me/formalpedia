-- Prove2me | Theorems.hex_1f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_X_6a4919057a94
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_X_6a4919057a94
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:14.88233+00:00
-- url     : https://prove2.me/theorems/1fd2842f-b302-5eaf-9ea5-438f85244ab4
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line theta Y cone Y X 6a4919057a94: P2 M Ground Theory Heights  Heights Lower Bound Free Line theta Y cone Y X 6a4919057a94
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line theta Y cone Y X 6a4919057a94 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line theta Y cone Y X 6a4919057a94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L183-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L183-L201

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_X_6a4919057a94 (n : SY II hII) : thetaY II hII (coneY II hII (X n)) = rhoY II hII (X n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«thetaY_coneY_X» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_X_6a4919057a94
