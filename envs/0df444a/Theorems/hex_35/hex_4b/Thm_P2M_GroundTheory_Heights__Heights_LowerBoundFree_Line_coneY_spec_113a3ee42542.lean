-- Prove2me | Theorems.hex_35.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_113a3ee42542
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_113a3ee42542
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:26.733448+00:00
-- url     : https://prove2.me/theorems/354bb280-539a-5a64-898d-48e4a624b477
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line cone Y spec 113a3ee42542: P2 M Ground Theory Heights  Heights Lower Bound Free Line cone Y spec 113a3ee42542
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line cone Y spec 113a3ee42542 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line cone Y spec 113a3ee42542 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L222-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L222-L228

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_113a3ee42542 (f : MRing (linePl II hII).ιY) :
    MvPolynomial.map (algebraMap (MvPolynomial (GIdx II hII) Ω) (linePl II hII).ΩY) (coneY II hII f) =
      mConeMap (linePl II hII).yY f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«coneY_spec» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_113a3ee42542
