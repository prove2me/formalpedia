-- Prove2me | solution 1 for UpperTheory.V.Loc.lemma2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:10:32.15358+00:00
-- url     : https://prove2.me/submissions/e8407948-188e-4647-b397-6aa3a7a5278c

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_cd.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CommutingUpperTriangularDistinct
import Definitions.hex_92.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtBasic
import Definitions.hex_cd.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ValuationRingClearLastRowEntry
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_47.hex_83.Thm_Formalism_MainNotions_GL3Theta_lift_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_60.hex_b7.Thm_UpperTheory_V_Loc_PosPhi_ctr_tmul
import Theorems.hex_d6.hex_61.Thm_UpperTheory_V_Loc_lemma2b
import Theorems.hex_64.hex_ad.Thm_UpperTheory_V_Loc_rtBasic
import Theorems.hex_36.hex_7b.Thm_UpperTheory_V_U3_GLift_hasMult
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CrysExt.incl_tmul
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Loc.PosPhi.ctr_tmul
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
namespace UpperTheory.V.Loc
section
variable {ι A C C' : Type} [CommRing A] [CommRing C] [CommRing C'] {M : ι → Matrix (Fin 3) (Fin 3) A}
  {d : ι → Fin 3 → A} {S T : Set ι}
private theorem conjugate_entry_map (X : Matrix (Fin 3) (Fin 3) A) (φ : A →+* C) (ψ : C →+* C') (h : GL (Fin 3) C) (a b : Fin 3) :
    ((((Matrix.GeneralLinearGroup.map ψ h)⁻¹ : GL (Fin 3) C') : Matrix (Fin 3) (Fin 3) C') * X.map (ψ.comp φ) *
      (Matrix.GeneralLinearGroup.map ψ h : Matrix (Fin 3) (Fin 3) C')) a b =
    ψ ((((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) * X.map φ * (h : Matrix (Fin 3) (Fin 3) C)) a b) := by
  rw [← map_inv, ← Matrix.map_apply (f := ψ), Matrix.map_mul, Matrix.map_mul]
  rfl
private theorem triangular_form_map {φ : A →+* C} {h : GL (Fin 3) C} (ψ : C →+* C') (H : TriangularForm M d S T φ h) :
    TriangularForm M d S T (ψ.comp φ) (Matrix.GeneralLinearGroup.map ψ h) :=
  ⟨fun g hg a b hab => by rw [conjugate_entry_map, H.1 g hg a b hab, map_zero],
    fun g hg a => by rw [conjugate_entry_map, H.2 g hg a]; rfl⟩
private theorem triangular_form_of_injective_map {φ : A →+* C} {h : GL (Fin 3) C} (ψ : C →+* C') (hψ : Function.Injective ψ)
    (H : TriangularForm M d S T (ψ.comp φ) (Matrix.GeneralLinearGroup.map ψ h)) : TriangularForm M d S T φ h :=
  ⟨fun g hg a b hab => hψ (by rw [← conjugate_entry_map, H.1 g hg a b hab, map_zero]),
    fun g hg a => hψ (by rw [← conjugate_entry_map, H.2 g hg a]; rfl)⟩
private theorem triangular_mul_diag {X Y : Matrix (Fin 3) (Fin 3) C} (hX : X.BlockTriangular id) (hY : Y.BlockTriangular id)
    (a : Fin 3) : (X * Y) a a = X a a * Y a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · rw [hX h, zero_mul]
    · rw [hY h, mul_zero]
  · simp
private theorem triangular_form_borel_change {φ : A →+* C} {h : GL (Fin 3) C} (hT : T ⊆ S) (H : TriangularForm M d S T φ h) (k : GL (Fin 3) C)
    (hk : ((k * h : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C).BlockTriangular id) : TriangularForm M d S T φ k⁻¹ := by
  obtain ⟨b, hb⟩ : ∃ b, b = k * h := ⟨_, rfl⟩
  rw [← hb] at hk
  obtain rfl : k = b * h⁻¹ := by rw [hb, mul_inv_cancel_right]
  have hi : ((b⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C).BlockTriangular id := by
    rw [Matrix.coe_units_inv]
    haveI := b.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular hk
  have e : ∀ X : Matrix (Fin 3) (Fin 3) C, (((b * h⁻¹)⁻¹⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) * X *
      ((b * h⁻¹)⁻¹ : GL (Fin 3) C) = b * (((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) * X * h) *
      (b⁻¹ : GL (Fin 3) C) := fun X => by
    simp only [inv_inv, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  have hU : ∀ g ∈ S, (((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) * (M g).map φ * h).BlockTriangular id :=
    fun g hg a b hab => H.1 g hg a b hab
  refine ⟨fun g hg a c hac => ?_, fun g hg a => ?_⟩
  · rw [e]
    exact ((hk.mul (hU g hg)).mul hi) hac
  · rw [e, triangular_mul_diag (hk.mul (hU g (hT hg))) hi, triangular_mul_diag hk (hU g (hT hg)), H.2 g hg a, mul_right_comm,
      ← triangular_mul_diag hk hi, Units.mul_inv, Matrix.one_apply_eq, one_mul]
end
private theorem exists_sl2_valuation_kill {F : Type} [Field F] (V : ValuationSubring F) (a b : F) :
    ∃ x y z w : V, x * w - y * z = 1 ∧ (z : F) * a + w * b = 0 := by
  by_cases ha : a = 0
  · exact ⟨0, -1, 1, 0, by simp, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨1, 0, 0, 1, by simp, by simp [hb]⟩
  rcases V.mem_or_inv_mem (b / a) with h | h
  · exact ⟨1, 0, -⟨_, h⟩, 1, by simp, by simp [ha]⟩
  · exact ⟨0, -1, 1, -⟨_, h⟩, by simp, by simp [hb]⟩
private theorem valuation_ring_clear_last_row_entry {F : Type} [Field F] (V : ValuationSubring F) (Y : Matrix (Fin 3) (Fin 3) F) (c : Fin 3) :
    ∃ k : Matrix (Fin 3) (Fin 3) V, k.det = 1 ∧ (k.map V.subtype * Y) 2 c = 0 ∧
      (Y 1 0 = 0 → Y 2 0 = 0 → (k.map V.subtype * Y) 1 0 = 0 ∧ (k.map V.subtype * Y) 2 0 = 0) := by
  obtain ⟨x, y, z, w, h1, h2⟩ := exists_sl2_valuation_kill V (Y 1 c) (Y 2 c)
  refine ⟨!![1, 0, 0; 0, x, y; 0, z, w], ?_, ?_, fun e1 e2 => ⟨?_, ?_⟩⟩
  · simpa [Matrix.det_fin_three] using h1
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h2
  · simp [Matrix.mul_apply, Fin.sum_univ_three, e1, e2]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, e1, e2]
private theorem valuation_ring_clear_first_column {F : Type} [Field F] (V : ValuationSubring F) (Y : Matrix (Fin 3) (Fin 3) F) :
    ∃ k : Matrix (Fin 3) (Fin 3) V, k.det = 1 ∧ (k.map V.subtype * Y) 1 0 = 0 ∧
      (k.map V.subtype * Y) 2 0 = Y 2 0 := by
  obtain ⟨x, y, z, w, h1, h2⟩ := exists_sl2_valuation_kill V (Y 0 0) (Y 1 0)
  refine ⟨!![x, y, 0; z, w, 0; 0, 0, 1], ?_, ?_, ?_⟩
  · simpa [Matrix.det_fin_three] using h1
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h2
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
private theorem upper_triangular_of_entries_zero {F : Type} [Field F] {Z : Matrix (Fin 3) (Fin 3) F} (h1 : Z 1 0 = 0) (h2 : Z 2 0 = 0)
    (h3 : Z 2 1 = 0) : Z.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simpa
private theorem iwasawa_triangularization {F : Type} [Field F] (V : ValuationSubring F) (X : Matrix (Fin 3) (Fin 3) F) :
    ∃ k : GL (Fin 3) V, ((k : Matrix (Fin 3) (Fin 3) V).map V.subtype * X).BlockTriangular id := by
  obtain ⟨k1, d1, a1, -⟩ := valuation_ring_clear_last_row_entry V X 0
  obtain ⟨k2, d2, a2, b2⟩ := valuation_ring_clear_first_column V (k1.map V.subtype * X)
  obtain ⟨k3, d3, a3, b3⟩ := valuation_ring_clear_last_row_entry V (k2.map V.subtype * (k1.map V.subtype * X)) 1
  obtain ⟨b3, c3⟩ := b3 a2 (b2.trans a1)
  obtain ⟨k, hk⟩ := (Matrix.isUnit_iff_isUnit_det (k3 * (k2 * k1))).2
    (by rw [Matrix.det_mul, Matrix.det_mul, d1, d2, d3, one_mul, one_mul]; exact isUnit_one)
  refine ⟨k, ?_⟩
  rw [hk, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  exact upper_triangular_of_entries_zero b3 c3 a3
private theorem exists_common_ring_same_kernel {A K L : Type} [CommRing A] [Field K] [Field L] (f : A →+* K) (g : A →+* L)
    (h : RingHom.ker f = RingHom.ker g) :
    ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T) (i : K →+* T) (j : L →+* T), i.comp f = j.comp g := by
  letI : Algebra (A ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  letI : Algebra (A ⧸ RingHom.ker f) L := (Ideal.Quotient.lift _ g fun a ha => by rwa [h] at ha).toAlgebra
  have h2 : Function.Injective (algebraMap (A ⧸ RingHom.ker f) L) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, h]
    exact ha
  refine ⟨TensorProduct (A ⧸ RingHom.ker f) K L, inferInstance,
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _ (RingHom.kerLift_injective f) h2,
    (Algebra.TensorProduct.includeLeft (S := A ⧸ RingHom.ker f)).toRingHom,
    Algebra.TensorProduct.includeRight.toRingHom, RingHom.ext fun a => ?_⟩
  exact ((Algebra.TensorProduct.includeLeft (S := A ⧸ RingHom.ker f) (A := K) (B := L)).commutes
    (Ideal.Quotient.mk _ a)).trans
    ((Algebra.TensorProduct.includeRight (A := K) (B := L)).commutes (Ideal.Quotient.mk _ a)).symm
private theorem triangular_form_finite_extension {ι A K B : Type} [CommRing A] [Field K] [CommRing B] [Nontrivial B]
    {M : ι → Matrix (Fin 3) (Fin 3) A} {d : ι → Fin 3 → A} {S T : Set ι} (f : A →+* K) (i : K →+* B)
    (h : GL (Fin 3) B) (H : TriangularForm M d S T (i.comp f) h) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K') (h' : GL (Fin 3) K'),
      TriangularForm M d S T ((algebraMap K K').comp f) h' := by
  classical
  letI := i.toAlgebra
  let s : Set B := Set.range (fun p : Fin 3 × Fin 3 => (h : Matrix (Fin 3) (Fin 3) B) p.1 p.2) ∪
    Set.range (fun p : Fin 3 × Fin 3 => ((h⁻¹ : GL (Fin 3) B) : Matrix (Fin 3) (Fin 3) B) p.1 p.2)
  have hs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  let B₀ := Algebra.adjoin K s
  haveI : Algebra.FiniteType K B₀ := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨s, hs, rfl⟩)
  let X : Matrix (Fin 3) (Fin 3) B₀ := fun a b => ⟨_, Algebra.subset_adjoin (Or.inl ⟨(a, b), rfl⟩)⟩
  let Y : Matrix (Fin 3) (Fin 3) B₀ := fun a b => ⟨_, Algebra.subset_adjoin (Or.inr ⟨(a, b), rfl⟩)⟩
  have hXY : X * Y = 1 := by
    apply Matrix.map_injective (f := B₀.val.toRingHom) Subtype.val_injective
    show (X * Y).map B₀.val.toRingHom = (1 : Matrix (Fin 3) (Fin 3) B₀).map B₀.val.toRingHom
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact h.mul_inv
  let h₀ : GL (Fin 3) B₀ := ⟨X, Y, hXY, mul_eq_one_comm.1 hXY⟩
  have H0 : TriangularForm M d S T ((algebraMap K B₀).comp f) h₀ :=
    triangular_form_of_injective_map B₀.val.toRingHom Subtype.val_injective H
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B₀
  letI := Ideal.Quotient.field m
  exact ⟨B₀ ⧸ m, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing K (B₀ ⧸ m), _,
    triangular_form_map (Ideal.Quotient.mk m) H0⟩
private theorem triangular_form_specialization {ι A F K : Type} [CommRing A] [Field F] [Field K]
    {M : ι → Matrix (Fin 3) (Fin 3) A} {d : ι → Fin 3 → A} {S T : Set ι} (hT : T ⊆ S) (φ : A →+* F) (f : A →+* K)
    (hf : RingHom.ker φ ≤ RingHom.ker f) (h : GL (Fin 3) F) (H : TriangularForm M d S T φ h) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K') (h' : GL (Fin 3) K'),
      TriangularForm M d S T ((algebraMap K K').comp f) h' := by
  haveI := RingHom.ker_isPrime f
  have hu : ∀ y : (RingHom.ker f).primeCompl, IsUnit (φ y) := fun y => Ne.isUnit fun e => y.2 (hf e)
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (S := Localization.AtPrime (RingHom.ker f)) hu)
  let g₀ : Localization.AtPrime (RingHom.ker f) →+* V := (IsLocalization.lift hu).codRestrict V.toSubring hV
  haveI : IsLocalHom g₀ := hl
  let g : A →+* V := g₀.comp (algebraMap _ _)
  have hg : V.subtype.comp g = φ := RingHom.ext fun a => IsLocalization.lift_eq hu a
  have hk : RingHom.ker f = RingHom.ker ((residue V).comp g) := by
    ext a
    rw [RingHom.mem_ker (f := (residue V).comp g), RingHom.comp_apply, residue_eq_zero_iff,
      ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (RingHom.ker f)) (RingHom.ker f) a,
      mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    exact (isUnit_map_iff g₀ _).not.symm
  obtain ⟨k, hk'⟩ := iwasawa_triangularization V h
  have H1 := triangular_form_borel_change hT H (Matrix.GeneralLinearGroup.map V.subtype k) hk'
  rw [← map_inv, ← hg] at H1
  have H2 := triangular_form_map (residue V) (triangular_form_of_injective_map V.subtype Subtype.val_injective H1)
  obtain ⟨B, _, _, i, j, e⟩ := exists_common_ring_same_kernel f _ hk
  have H3 := triangular_form_map j H2
  rw [← e] at H3
  exact triangular_form_finite_extension f i _ H3
private theorem triangular_in_iff_triangular_form {O A C D : Type} [CommRing O] [CommRing A] [CommRing C] [Algebra O A] [Algebra O C] [Group D]
    (η : D →* ℤˣ) (Ψ : D →* Oˣ) (I : Subgroup D) (u : D →* GG 3 A) (hu : HasMult η u) (φ : A →ₐ[O] C)
    (h : GL (Fin 3) C) : UpperTheory.V.UnitaryThreeInertia.TriIn η Ψ I (push φ u) h ↔
      TriangularForm (fun g => (u g).mat) (fun g a => algebraMap O A (UpperTheory.V.UnitaryThreeInertia.psi Ψ a g)) {g | η g = 1}
        {g | g ∈ I ∧ η g = 1} φ h := by
  have e : ∀ g, η g = 1 → (conjBy h⁻¹ (push φ u) g).mat =
      ((h⁻¹ : GL (Fin 3) C) : Matrix (Fin 3) (Fin 3) C) * (u g).mat.map (φ : A →+* C) * h := by
    intro g hg
    have h1 : (push φ u g).right = 1 := (hu g).trans hg
    have h2 : (push φ u g).left.val = (u g).mat.map (φ : A →+* C) := rfl
    rw [← h2]
    simp [conjBy, GG.mat, h1]
  have hw : ∀ a b : Fin 3, wt a b < 0 ↔ b < a := by decide
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg a b hab => ?_, fun g hg a => ?_⟩
    · rw [← e g hg]
      exact h1 g hg a b ((hw a b).2 hab)
    · rw [← e g hg.2, h2 g hg.1 hg.2 a]
      exact (φ.commutes _).symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg a b hab => ?_, fun g hg hg' a => ?_⟩
    · rw [e g hg]
      exact h1 g hg a b ((hw a b).1 hab)
    · rw [e g hg', h2 g ⟨hg, hg'⟩ a]
      exact φ.commutes _
end UpperTheory.V.Loc
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
namespace UpperTheory.V.Loc
theorem _root_.solution :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ) (K : Type) [Field K] [Algebra O K] (r : GQ l →* GG 3 K), D.On U r → ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Algebra O K') (_ : IsScalarTower O K K') (_ : FiniteDimensional K K') (h : GL (Fin 3) K'), UpperTheory.V.UnitaryThreeInertia.TriIn D.η D.Ψ (Iq l) ((GG.map (algebraMap K K')).comp r) h := by
  intro hP l _ O _ _ _ _ _ _ _ D U K _ _ r ⟨f, hr, hf⟩
  obtain ⟨-, hp, hl, -⟩ := UpperTheory.V.Loc.rtBasic hP D U
  haveI : IsDomain (D.Rt U) := Ideal.Quotient.isDomain _
  let φ : U.R →ₐ[O] FractionRing (D.Rt U) :=
    (IsScalarTower.toAlgHom O (D.Rt U) (FractionRing (D.Rt U))).comp (Ideal.Quotient.mkₐ O _)
  have hφ : RingHom.ker φ = D.It U := by
    ext a
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (D.Rt U) (FractionRing (D.Rt U)))
  have hl0 : ((l : ℕ) : FractionRing (D.Rt U)) ≠ 0 := fun e => hl (by rw [← hφ, RingHom.mem_ker, map_natCast, e])
  haveI : CharZero (FractionRing (D.Rt U)) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra h0
    have h1 : (n : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.2 h0
    have h2 := congrArg ((algebraMap O (FractionRing (D.Rt U))).comp (algebraMap ℤ_[l] O))
      (PadicInt.unitCoeff_spec h1)
    rw [map_natCast, hn, map_mul, map_pow, map_natCast] at h2
    exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ hl0) h2.symm
  obtain ⟨⟨h, H⟩, -⟩ := UpperTheory.V.Loc.lemma2b hP D U _ (push φ U.r.hom) ⟨φ, rfl, hφ.ge⟩
  rw [UpperTheory.V.Loc.triangular_in_iff_triangular_form _ _ _ _ U.r.hasMult] at H
  obtain ⟨K', _, _, _, h', H'⟩ := UpperTheory.V.Loc.triangular_form_specialization (fun g hg => hg.2) _ (f : U.R →+* K) (hφ.le.trans hf) h H
  letI : Algebra O K' := ((algebraMap K K').comp (algebraMap O K)).toAlgebra
  haveI : IsScalarTower O K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h', ?_⟩
  subst hr
  exact (UpperTheory.V.Loc.triangular_in_iff_triangular_form _ _ _ _ U.r.hasMult ((IsScalarTower.toAlgHom O K K').comp f) h').2 H'
end UpperTheory.V.Loc
