-- Prove2me | Theorems.hex_00.hex_82.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_localization_span_singleton_dvr_7f6d44bcc003
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_localization_span_singleton_dvr_7f6d44bcc003
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:42:12.41452+00:00
-- url     : https://prove2.me/theorems/0082915c-db4c-4521-a67e-507d74e07643
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles localization span singleton dvr 7f6d44bcc003: P2 M Ground Theory Heights  Heights Flag Bundles localization span singleton dvr 7f6d44bcc003
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles localization span singleton dvr 7f6d44bcc003 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles localization span singleton dvr 7f6d44bcc003 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PDiagonalLocalDVR.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PDiagonalLocalDVR.lean#L9-L29

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_a8.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PDiagonalLocalDVR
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
open MvPolynomial IsLocalRing

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_localization_span_singleton_dvr_7f6d44bcc003 {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (a : A) (ha : a ≠ 0) [hP : (Ideal.span {a}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {a})) ∧
      Irreducible (algebraMap A (Localization.AtPrime (Ideal.span {a})) a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«localization_span_singleton_dvr» := P2M_GroundTheory_Heights__Heights_FlagBundles_localization_span_singleton_dvr_7f6d44bcc003
