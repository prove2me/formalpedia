-- Prove2me | Theorems.hex_19.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockScale_e52a7fad7c7e
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockScale_e52a7fad7c7e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:13:51.914256+00:00
-- url     : https://prove2.me/theorems/1949209d-1c58-57b1-9d61-4dfd0b1d2ec9
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR eval  block Scale e52a7fad7c7e: P2 M Ground Theory Heights  Heights Numbers DVR eval  block Scale e52a7fad7c7e
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR eval  block Scale e52a7fad7c7e construction uses the P2 M Ground Theory Heights  Heights Numbers DVR eval  block Scale e52a7fad7c7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L30-L38

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_c2.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpValuationCentre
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
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} {R T : Type*} [CommRing R] [CommRing T]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockScale_e52a7fad7c7e (f : R →+* T) (t : K → T) (a : (Σ k, ι k) → T) {F : MRing ι R} {b : K → ℕ}
    (hF : IsMultiHomog F b) :
    eval₂ f (fun s => t s.1 * a s) F = (∏ k, t k ^ b k) * eval₂ f a F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«eval₂_blockScale» := P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockScale_e52a7fad7c7e
