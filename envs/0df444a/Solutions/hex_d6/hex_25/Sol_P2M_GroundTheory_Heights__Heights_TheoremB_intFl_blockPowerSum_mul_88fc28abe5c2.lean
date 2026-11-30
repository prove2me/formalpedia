-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPowerSum_mul_88fc28abe5c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:42:35.361055+00:00
-- url     : https://prove2.me/submissions/7d89788c-5751-4d48-9641-9c40681a4fa5

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c5.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_AntisymmetrizeBlockVandermondeOf
import Definitions.hex_a6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShFormula
import Theorems.hex_70.hex_39.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_DividedDifferenceOfVandermonde_intersectionNumber_baseChange_f96b4ef5e673
import Theorems.hex_99.hex_45.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FibreTranslationInvariance_intersectionNumber_baseChange_3d6d70b6bd77
import Theorems.hex_b5.hex_36.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagIntegralKillsPowerSums_intersectionNumber_baseChange_c9e02b906a68
import Theorems.hex_f1.hex_20.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_ShiftTotalValues_intersectionNumber_baseChange_cec9bc5bd23f
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (k : ℕ) (σ : Fin d.f) (G : XPoly d)
    (hk1 : 1 ≤ k) (hkN : k ≤ d.N) :
    intFl d (RestTerms.blockPowerSum d.f d.N k σ * G) = 0 := by
  simp only [intFl, LinearMap.smul_apply, flagIntegralLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [RestTerms.FlagIntegralKillsPowerSums.intersectionNumber_baseChange d.f d.N k σ G hk1 hkN, smul_zero]
end GroundTheory.Heights₂.Heights.TheoremB
