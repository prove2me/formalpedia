-- Prove2me | Theorems.hex_10.hex_20.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_finRotate_pow_val_c4d9908c652d
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_finRotate_pow_val_c4d9908c652d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:49:52.80009+00:00
-- url     : https://prove2.me/theorems/1020bfd5-5ebb-4521-8238-ee60ad775842
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One fin Rotate pow val c4d9908c652d: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One fin Rotate pow val c4d9908c65
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One fin Rotate pow val c4d9908c652d construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One fin Rotate pow val c4d9908c652d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L74-L82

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_finRotate_pow_val_c4d9908c652d (n k : ℕ) (x : Fin n) : (((finRotate n) ^ k) x : ℕ) = ((x : ℕ) + k) % n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«finRotate_pow_val» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_finRotate_pow_val_c4d9908c652d
