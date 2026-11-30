-- Prove2me | Theorems.hex_09.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntermediateRingQuotLength_smul_top_eq_span_79ee9c715187
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_IntermediateRingQuotLength_smul_top_eq_span_79ee9c715187
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T04:08:57.207573+00:00
-- url     : https://prove2.me/theorems/097a7051-3f4a-4e32-8be7-aadb8502237a
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Intermediate Ring Quot Length smul top eq span 79ee9c715187: P2 M Ground Theory Heights  Heights Numbers DVR Intermediate Ring Quot Length smul top eq s
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Intermediate Ring Quot Length smul top eq span 79ee9c715187 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Intermediate Ring Quot Length smul top eq span 79ee9c715187 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PIntermediateRingQuotLength.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PIntermediateRingQuotLength.lean#L15-L17

import Mathlib
import Definitions.hex_d4.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOrderLe
import Definitions.hex_cc.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PTorsionFreeQuotientLength
import Definitions.hex_20.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PIntermediateRingQuotLength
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
universe u
open Module Submodule
open scoped Pointwise
open GroundTheory.Heights₂.Heights.NumbersDVR.IntermediateRingQuotLength

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_IntermediateRingQuotLength_smul_top_eq_span_79ee9c715187 {A : Type*} [CommRing A] (a : A) :
    (a • ⊤ : Submodule A A) = Ideal.span {a} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«IntermediateRingQuotLength».«smul_top_eq_span» := P2M_GroundTheory_Heights__Heights_NumbersDVR_IntermediateRingQuotLength_smul_top_eq_span_79ee9c715187
