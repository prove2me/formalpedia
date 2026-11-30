-- Prove2me | Theorems.hex_0f.hex_60.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_eq_div_of_mem_blowUpLocRing_f74838c530c9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_eq_div_of_mem_blowUpLocRing_f74838c530c9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:13:35.159986+00:00
-- url     : https://prove2.me/theorems/0f60727c-9e1e-5228-a863-7be522bff59e
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR exists eq div of mem blow Up Loc Ring f74838c530c9: P2 M Ground Theory Heights  Heights Numbers DVR exists eq div of mem blow Up Loc Ring f74838c530c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR exists eq div of mem blow Up Loc Ring f74838c530c9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR exists eq div of mem blow Up Loc Ring f74838c530c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L72-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L72-L104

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_eq_div_of_mem_blowUpLocRing_f74838c530c9 {P : Ideal (MRing ι R)} [P.IsPrime] {u : J → MRing ι R}
    {Q : Ideal (MRing (extIdx ι J) R)} (hQ : Q.IsPrime) (hle : blowUpOf P u ≤ Q)
    {z : FractionRing (MRing ι R ⧸ P)} (hz : z ∈ blowUpLocRing P u Q) :
    ∃ (b : Option K → ℕ) (F G : MRing (extIdx ι J) R), IsMultiHomog F b ∧ IsMultiHomog G b ∧ G ∉ Q ∧
      z = algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u F) /
        algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u G) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«exists_eq_div_of_mem_blowUpLocRing» := P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_eq_div_of_mem_blowUpLocRing_f74838c530c9
