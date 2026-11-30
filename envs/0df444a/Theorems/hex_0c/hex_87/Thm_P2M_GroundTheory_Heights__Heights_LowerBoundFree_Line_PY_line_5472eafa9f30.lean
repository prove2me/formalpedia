-- Prove2me | Theorems.hex_0c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_PY_line_5472eafa9f30
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_PY_line_5472eafa9f30
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:39.578511+00:00
-- url     : https://prove2.me/theorems/0c87e7fc-0289-53c8-aa18-9b5861e073ad
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line PY line 5472eafa9f30: P2 M Ground Theory Heights  Heights Lower Bound Free Line PY line 5472eafa9f30
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line PY line 5472eafa9f30 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line PY line 5472eafa9f30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L230-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L230-L247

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_PY_line_5472eafa9f30 : (linePl II hII).PY = ⊥ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«PY_line» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_PY_line_5472eafa9f30
