-- Prove2me | solution 1 for GlobalTheory.ConstituentsCompare.enlargement_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:28:57.059334+00:00
-- url     : https://prove2.me/submissions/4a650e41-0081-4f91-b54e-9e2288939c6b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_36.hex_93.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstituentShape
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ee.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplificationStatement
import Definitions.hex_d7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOfStatement
import Definitions.hex_27.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimplificationUniqueUpToConjStatement
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimplificationOfLinearEquivStatement
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSupStatement
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockSumSemisimpleStatement
import Definitions.hex_be.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleSpanAfterMapStatement
import Definitions.hex_92.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRestrictEqTopOfSimpleStatement
import Definitions.hex_89.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrredOfAbsIrrStatement
import Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjectiveStatement
import Definitions.hex_a1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionFractionFieldStatement
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuousStatement
import Definitions.hex_92.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageFiniteExtensionStatement
import Definitions.hex_0c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlacesStatement
import Definitions.hex_b3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSSRepMapOfAbsIrrDistinct
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_ConstituentsCompare_isSSRep_map_of_absIrrDistinct
import Theorems.hex_85.hex_61.Thm_GlobalTheory_ConstituentsCompare_iota_facts
import Theorems.hex_ac.hex_58.Thm_GlobalTheory_ConstituentsCompare_cpol_mapRep
import Theorems.hex_61.hex_91.Thm_GlobalTheory_ConstituentsCompare_mapRep_mapRep
import Theorems.hex_12.hex_6c.Thm_GlobalTheory_ConstituentsCompare_coe_mapRep
import Theorems.hex_00.hex_94.Thm_GlobalTheory_ConstituentsCompare_cpol_bar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d2.hex_50.Thm_GlobalTheory_T_absIrrDistinct_map_surjective
import Theorems.hex_59.hex_75.Thm_GlobalTheory_T_image_finite_extension
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstituentsCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open Polynomial Formalism.ConjugateSelfDual
variable (D : D7) (i : D.nd.Loc)
variable {D i}
namespace GlobalTheory.ConstituentsCompare
theorem _root_.solution (hBN : BrauerNesbitt) (hd : FrobDense D i) (r : IndefiniteRowSideFullHecke.SemisimplificationConstituents.RepFam D i)
    (hr : GoodR D.nd i r) (h : IndefiniteRowSideFullHecke.ResidualConstituentShape.ConstituentsOver D.nd i r) :
    IndefiniteRowSideFullHecke.ResidualConstituentShape.EnlargementAt D.nd D.naut i := by
  intro ρ hρ
  have hc : ∀ x g, IndefiniteRowSideFullHecke.ResidualConstituentShape.cpol (ρ x) g = (IndefiniteRowSideFullHecke.ResidualConstituentShape.cpol (r x) g).map (iotaOQ D.nd D.naut i) :=
    fun x g => (cpol_bar hd (hr x) (hρ x) g).trans (cpol_mapRep _ _ g)
  refine ⟨?_, fun x y g n => ?_⟩
  · obtain ⟨L, hL, hmem⟩ := GlobalTheory.T.image_finite_extension (D.nd.l i) (D.naut.iotaQ i) (D.naut.iotaQ_alg i)
    refine ⟨⟨L, hL⟩, fun a => (hmem _).2 ⟨a, rfl⟩, fun x => ?_⟩
    obtain ⟨f, hf, hfc⟩ : ∃ f : KK D.nd i →+* L, Function.Surjective f ∧
        (algebraMap L (Qbar (D.nd.l i))).comp f = D.naut.iotaQ i := by
      refine ⟨(D.naut.iotaQ i).codRestrict L.toSubfield.toSubring (fun a => (hmem _).2 ⟨a, rfl⟩), ?_,
        RingHom.ext fun _ => rfl⟩
      rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := (hmem y).1 hy
      exact ⟨a, rfl⟩
    have hA := GlobalTheory.T.absIrrDistinct_map_surjective f hf _ (h.1 x).2
    refine ⟨mapRep f (mapRep (toK D.nd i) (r x)), ?_, ?_⟩
    swap
    · rw [coe_mapRep, coe_mapRep]
      exact hA
    have hss : IsSSRep (mapRep (D.naut.iotaQ i) (mapRep (toK D.nd i) (r x))) :=
      isSSRep_map_of_absIrrDistinct _ _ (h.1 x).2
    rw [mapRep_mapRep] at hss
    replace hss : IsSSRep (mapRep (iotaOQ D.nd D.naut i) (r x)) := hss
    have hcp := fun g => cpol_bar hd (hr x) (hρ x) g
    unfold IndefiniteRowSideFullHecke.ResidualConstituentShape.cpol at hcp
    obtain ⟨P, hP⟩ := hBN (GE D.nd) (Qbar (D.nd.l i)) D.R.nV (ρ x) (mapRep (iotaOQ D.nd D.naut i) (r x))
      (hρ x).2.1 hss hcp
    refine ⟨P, fun g => ?_⟩
    rw [← hP g, mapRep_mapRep f, hfc, mapRep_mapRep]
    rfl
  · rw [hc, hc, Polynomial.coeff_map, Polynomial.coeff_map, ← map_sub]
    refine ⟨(iota_facts D i).1 _, (iota_facts D i).2.1 _ ?_⟩
    have := congrArg (fun p => Polynomial.coeff p n) (h.2 x y g)
    unfold redRep at this
    simp only [cpol_mapRep, Polynomial.coeff_map] at this
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, this, sub_self]
end GlobalTheory.ConstituentsCompare
