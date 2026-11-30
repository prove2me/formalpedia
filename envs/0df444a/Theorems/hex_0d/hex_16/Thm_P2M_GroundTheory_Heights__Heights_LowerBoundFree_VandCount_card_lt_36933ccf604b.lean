-- Prove2me | Theorems.hex_0d.hex_16.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandCount_card_lt_36933ccf604b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandCount_card_lt_36933ccf604b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:10:17.98163+00:00
-- url     : https://prove2.me/theorems/0d16fea4-4e41-5ff3-a361-ad462b55746b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vand Count card lt 36933ccf604b: P2 M Ground Theory Heights  Heights Lower Bound Free Vand Count card lt 36933ccf604b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vand Count card lt 36933ccf604b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vand Count card lt 36933ccf604b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandCount.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandCount.lean#L7-L17

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_9c.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVandCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandCount_card_lt_36933ccf604b (N : ℕ) :
    (Finset.univ.filter (fun ab : Fin N × Fin N => ab.1 < ab.2)).card = N * (N - 1) / 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VandCount».«card_lt» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandCount_card_lt_36933ccf604b
