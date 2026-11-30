-- Prove2me | Theorems.hex_2c.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_blowUpOf_of_comap_liftForm_le_f529edafeb71
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_blowUpOf_of_comap_liftForm_le_f529edafeb71
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:34:50.599286+00:00
-- url     : https://prove2.me/theorems/2cb22a35-da21-5988-80a4-a3e66e7c63d5
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR eq blow Up Of of comap lift Form le f529edafeb71: P2 M Ground Theory Heights  Heights Numbers DVR eq blow Up Of of comap lift Form le f529edafeb71
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR eq blow Up Of of comap lift Form le f529edafeb71 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR eq blow Up Of of comap lift Form le f529edafeb71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFamilyFinite.lean#L47-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFamilyFinite.lean#L47-L74

import Mathlib
import Definitions.hex_2e.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFamilyFiniteCut
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_9b.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocalChart
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_32.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFamilyFinite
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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_blowUpOf_of_comap_liftForm_le_f529edafeb71 {K : Type} [DecidableEq K] {ι : K → Type} {J : Type} {R : Type*}
    [CommRing R] {P : Ideal (MRing ι R)} {u : J → MRing ι R} {Q : Ideal (MRing (extIdx ι J) R)}
    (hQp : Q.IsPrime) (hQh : IsMultiHomogIdeal Q) (hle : blowUpOf P u ≤ Q) {j : J}
    (hj : (newVar j : MRing (extIdx ι J) R) ∉ Q)
    (hc : Q.comap (liftForm (ι := ι) (J := J) (R := R)) ≤ P) : Q = blowUpOf P u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«eq_blowUpOf_of_comap_liftForm_le» := P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_blowUpOf_of_comap_liftForm_le_f529edafeb71
