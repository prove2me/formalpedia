-- Prove2me | Theorems.hex_32.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_X_0a88f3cca3a8
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_X_0a88f3cca3a8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:44.262138+00:00
-- url     : https://prove2.me/theorems/329efee3-5d2b-4369-9b2b-6f74c21b9d28
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line cone Y spec X 0a88f3cca3a8: P2 M Ground Theory Heights  Heights Lower Bound Free Line cone Y spec X 0a88f3cca3a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line cone Y spec X 0a88f3cca3a8 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line cone Y spec X 0a88f3cca3a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L210-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L210-L220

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_X_0a88f3cca3a8 (n : SY II hII) :
    MvPolynomial.map (algebraMap (MvPolynomial (GIdx II hII) Ω) (linePl II hII).ΩY) (coneY II hII (X n)) =
      mConeMap (linePl II hII).yY (X n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«coneY_spec_X» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_X_0a88f3cca3a8
