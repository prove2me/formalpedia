-- Prove2me | Theorems.hex_29.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_mul_eval_sub_one_b9203af23427
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_mul_eval_sub_one_b9203af23427
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:20.568282+00:00
-- url     : https://prove2.me/theorems/29f9d253-455b-5e1d-bc08-639f1f718d3d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch mul eval sub one b9203af23427: P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch mul eval sub one b9203af2
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch mul eval sub one b9203af23427 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch mul eval sub one b9203af23427 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandermondeBranch.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandermondeBranch.lean#L15-L18

import Mathlib
import Definitions.hex_94.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVandermondeBranch
import Definitions.hex_01.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVandermondeBranch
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
open Polynomial Finset Equiv

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_mul_eval_sub_one_b9203af23427 (k : ℕ) (x : ℚ) :
    x * (descPochhammer ℚ k).eval (x - 1) = (descPochhammer ℚ k).eval x * (x - k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VandermondeBranch».«mul_eval_sub_one» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_mul_eval_sub_one_b9203af23427
