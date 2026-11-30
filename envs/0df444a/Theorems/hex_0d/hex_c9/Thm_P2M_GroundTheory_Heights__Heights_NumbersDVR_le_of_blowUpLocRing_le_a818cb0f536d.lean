-- Prove2me | Theorems.hex_0d.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_le_of_blowUpLocRing_le_a818cb0f536d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_le_of_blowUpLocRing_le_a818cb0f536d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:14:04.965707+00:00
-- url     : https://prove2.me/theorems/0dc9de48-8652-4c12-9501-6f2462109b01
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR le of blow Up Loc Ring le a818cb0f536d: P2 M Ground Theory Heights  Heights Numbers DVR le of blow Up Loc Ring le a818cb0f536d
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR le of blow Up Loc Ring le a818cb0f536d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR le of blow Up Loc Ring le a818cb0f536d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L153-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L153-L161

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_le_of_blowUpLocRing_le_a818cb0f536d {P : Ideal (MRing ι R)} [P.IsPrime] {u : J → MRing ι R}
    {Q Q' : Ideal (MRing (extIdx ι J) R)} (hQ : Q.IsPrime) (hQh : IsMultiHomogIdeal Q)
    (hrel : IsRelevant Q) (hle : blowUpOf P u ≤ Q) (hle' : blowUpOf P u ≤ Q')
    (hsub : blowUpLocRing P u Q' ≤ blowUpLocRing P u Q) : Q ≤ Q' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«le_of_blowUpLocRing_le» := P2M_GroundTheory_Heights__Heights_NumbersDVR_le_of_blowUpLocRing_le_a818cb0f536d
