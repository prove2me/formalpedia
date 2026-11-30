-- Prove2me | Theorems.hex_2b.hex_07.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_bcb85f3783ed
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_bcb85f3783ed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:40.624841+00:00
-- url     : https://prove2.me/theorems/2b07106a-71ff-45c2-b74d-28fbf2222c83
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line theta Y cone Y bcb85f3783ed: P2 M Ground Theory Heights  Heights Lower Bound Free Line theta Y cone Y bcb85f3783ed
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line theta Y cone Y bcb85f3783ed construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line theta Y cone Y bcb85f3783ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L203-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L203-L208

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_bcb85f3783ed (f : MRing (linePl II hII).ιY) : thetaY II hII (coneY II hII f) = rhoY II hII f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«thetaY_coneY» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_bcb85f3783ed
