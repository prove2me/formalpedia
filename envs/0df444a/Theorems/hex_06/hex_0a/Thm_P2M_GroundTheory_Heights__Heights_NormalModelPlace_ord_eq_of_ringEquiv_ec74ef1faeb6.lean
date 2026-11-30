-- Prove2me | Theorems.hex_06.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_ord_eq_of_ringEquiv_ec74ef1faeb6
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_ord_eq_of_ringEquiv_ec74ef1faeb6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:36:23.962231+00:00
-- url     : https://prove2.me/theorems/060a16d7-1306-5551-b3d0-d270947e9ba7
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place ord eq of ring Equiv ec74ef1faeb6: P2 M Ground Theory Heights  Heights Normal Model Place ord eq of ring Equiv ec74ef1faeb6
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place ord eq of ring Equiv ec74ef1faeb6 construction uses the P2 M Ground Theory Heights  Heights Normal Model Place ord eq of ring Equiv ec74ef1faeb6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L13-L27

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_ord_eq_of_ringEquiv_ec74ef1faeb6 {A C : Type*} [CommRing A] [CommRing C] (e : A ≃+* C) (x : A) :
    Ring.ord A x = Ring.ord C (e x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«ord_eq_of_ringEquiv» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_ord_eq_of_ringEquiv_ec74ef1faeb6
