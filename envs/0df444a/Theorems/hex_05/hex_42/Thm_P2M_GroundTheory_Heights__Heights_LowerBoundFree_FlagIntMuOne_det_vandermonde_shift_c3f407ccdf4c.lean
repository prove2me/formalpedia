-- Prove2me | Theorems.hex_05.hex_42.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_vandermonde_shift_c3f407ccdf4c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_vandermonde_shift_c3f407ccdf4c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:49:29.95888+00:00
-- url     : https://prove2.me/theorems/0542a612-a50f-5f6a-9b9c-f48e00eef86f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det vandermonde shift c3f407ccdf4c: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det vandermonde shift c3f4
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det vandermonde shift c3f407ccdf4c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det vandermonde shift c3f407ccdf4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L13-L24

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_vandermonde_shift_c3f407ccdf4c (j m : ℕ) :
    (vandermonde fun r : Fin m => ((j + r : ℕ) : ℚ)).det = ∏ i : Fin m, ((i : ℕ).factorial : ℚ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«det_vandermonde_shift» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_vandermonde_shift_c3f407ccdf4c
