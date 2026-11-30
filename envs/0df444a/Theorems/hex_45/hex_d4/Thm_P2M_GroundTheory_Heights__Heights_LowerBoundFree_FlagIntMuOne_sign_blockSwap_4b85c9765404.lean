-- Prove2me | Theorems.hex_45.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_sign_blockSwap_4b85c9765404
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_sign_blockSwap_4b85c9765404
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:49:38.838496+00:00
-- url     : https://prove2.me/theorems/45d4de50-b917-59a4-b1eb-c81281fabfa7
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One sign block Swap 4b85c9765404: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One sign block Swap 4b85c9765404
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One sign block Swap 4b85c9765404 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One sign block Swap 4b85c9765404 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L94-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L94-L100

import Mathlib
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open Matrix Finset

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_sign_blockSwap_4b85c9765404 (j m : ℕ) : Equiv.Perm.sign (blockSwap j m) = (-1) ^ (j * m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«sign_blockSwap» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_sign_blockSwap_4b85c9765404
