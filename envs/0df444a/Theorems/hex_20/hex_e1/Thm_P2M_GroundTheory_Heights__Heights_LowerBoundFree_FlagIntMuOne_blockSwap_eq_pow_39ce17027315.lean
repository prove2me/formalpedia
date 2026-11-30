-- Prove2me | Theorems.hex_20.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_eq_pow_39ce17027315
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_eq_pow_39ce17027315
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:49:58.733457+00:00
-- url     : https://prove2.me/theorems/20e18319-8042-484e-b077-78b024161a35
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap eq pow 39ce17027315: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap eq pow 39ce17027315
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap eq pow 39ce17027315 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap eq pow 39ce17027315 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L84-L92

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_eq_pow_39ce17027315 (j m : ℕ) : blockSwap j m = (finRotate (j + m)) ^ m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«blockSwap_eq_pow» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_eq_pow_39ce17027315
