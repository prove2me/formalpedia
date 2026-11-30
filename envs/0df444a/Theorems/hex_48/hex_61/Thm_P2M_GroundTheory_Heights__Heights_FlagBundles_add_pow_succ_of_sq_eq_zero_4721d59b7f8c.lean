-- Prove2me | Theorems.hex_48.hex_61.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_add_pow_succ_of_sq_eq_zero_4721d59b7f8c
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_add_pow_succ_of_sq_eq_zero_4721d59b7f8c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:51:18.150697+00:00
-- url     : https://prove2.me/theorems/4861523b-6b82-447a-83a3-6c3a19ed8498
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles add pow succ of sq eq zero 4721d59b7f8c: P2 M Ground Theory Heights  Heights Flag Bundles add pow succ of sq eq zero 4721d59b7f8c
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles add pow succ of sq eq zero 4721d59b7f8c construction uses the P2 M Ground Theory Heights  Heights Flag Bundles add pow succ of sq eq zero 4721d59b7f8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PTopPowerDiagonal.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PTopPowerDiagonal.lean#L9-L15

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_66.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PTopPowerDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Finset

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_add_pow_succ_of_sq_eq_zero_4721d59b7f8c {S : Type*} [CommRing S] {x y : S} (hx : x ^ 2 = 0)
    (m : ℕ) : (x + y) ^ (m + 1) = y ^ (m + 1) + ((m : S) + 1) * x * y ^ m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«add_pow_succ_of_sq_eq_zero» := P2M_GroundTheory_Heights__Heights_FlagBundles_add_pow_succ_of_sq_eq_zero_4721d59b7f8c
