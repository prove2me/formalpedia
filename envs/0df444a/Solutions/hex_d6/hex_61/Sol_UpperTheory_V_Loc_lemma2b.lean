-- Prove2me | solution 1 for UpperTheory.V.Loc.lemma2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:34:49.380911+00:00
-- url     : https://prove2.me/submissions/30790d5c-a97a-4108-a764-a5f779829dd3

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_f5.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ScalarMap
import Definitions.hex_21.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycInertia
import Definitions.hex_39.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IqBasic
import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalizeThreeByThree
import Definitions.hex_cd.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CommutingUpperTriangularDistinct
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
import Theorems.hex_4e.hex_62.Thm_UpperTheory_Reformulated_B_DiagonalizeThreeByThree_diagonalize_three_by_three_split
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_14.hex_a3.Thm_UpperTheory_V_IsConjOm_cyc
import Theorems.hex_60.hex_b7.Thm_UpperTheory_V_Loc_PosPhi_ctr_tmul
import Theorems.hex_f0.hex_dd.Thm_UpperTheory_V_Loc_cycInertia
import Theorems.hex_45.hex_ee.Thm_UpperTheory_V_Loc_iqBasic
import Theorems.hex_ed.hex_9f.Thm_UpperTheory_V_Loc_lemma2a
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
private theorem commuting_upper_triangular_distinct {K : Type} [Field K] (d : Fin 3 → K) (hd : Function.Injective d)
    (A k B : Matrix (Fin 3) (Fin 3) K) (h : A * k = k * B)
    (hA : ∀ a b, wt a b < 0 → A a b = 0) (hB : ∀ a b, wt a b < 0 → B a b = 0)
    (hA' : ∀ a, A a a = d a) (hB' : ∀ a, B a a = d a) : ∀ a b, wt a b < 0 → k a b = 0 := by
  have a10 := hA 1 0 (by decide)
  have a20 := hA 2 0 (by decide)
  have a21 := hA 2 1 (by decide)
  have b10 := hB 1 0 (by decide)
  have b20 := hB 2 0 (by decide)
  have b21 := hB 2 1 (by decide)
  have d01 : d 0 - d 1 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have d02 : d 0 - d 2 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have d12 : d 1 - d 2 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have e20 := congrFun (congrFun h 2) 0
  have e21 := congrFun (congrFun h 2) 1
  have e10 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, b10, b20, b21, hA', hB'] at e20 e21 e10
  have k20 : k 2 0 = 0 := (mul_eq_zero.1 (show (d 0 - d 2) * k 2 0 = 0 by linear_combination -e20)).resolve_left d02
  rw [k20] at e21 e10
  have k21 : k 2 1 = 0 := (mul_eq_zero.1 (show (d 1 - d 2) * k 2 1 = 0 by linear_combination -e21)).resolve_left d12
  have k10 : k 1 0 = 0 := (mul_eq_zero.1 (show (d 0 - d 1) * k 1 0 = 0 by linear_combination -e10)).resolve_left d01
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | assumption
private theorem diagonalize_three_by_three_split {K : Type} [Field K] (d : Fin 3 → K) (hd : Function.Injective d)
    (M : Matrix (Fin 3) (Fin 3) K) (hM : M.charpoly = ∏ a, (X - C (d a))) :
    ∃ h : GL (Fin 3) K, ((h⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * M * h = Matrix.diagonal d :=
  _root_.UpperTheory.Reformulated.B.DiagonalizeThreeByThree.diagonalize_three_by_three_split d hd M hM
private theorem three_eigenvalue_product_zero {K : Type} [Field K] (d p : Fin 3 → K) (hd : Function.Injective d)
    (N : Matrix (Fin 3) (Fin 3) K)
    (h0 : (N - Matrix.scalar _ (p 0)) * (Matrix.diagonal d - Matrix.scalar _ (d 1)) *
      (Matrix.diagonal d - Matrix.scalar _ (d 2)) = 0)
    (h1 : (Matrix.diagonal d - Matrix.scalar _ (d 0)) * (N - Matrix.scalar _ (p 1)) *
      (Matrix.diagonal d - Matrix.scalar _ (d 2)) = 0)
    (h2 : (Matrix.diagonal d - Matrix.scalar _ (d 0)) * (Matrix.diagonal d - Matrix.scalar _ (d 1)) *
      (N - Matrix.scalar _ (p 2)) = 0) :
    (∀ a b, wt a b < 0 → N a b = 0) ∧ ∀ a, N a a = p a := by
  have d01 : d 0 - d 1 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have d02 : d 0 - d 2 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have d12 : d 1 - d 2 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have d10 : d 1 - d 0 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have d20 : d 2 - d 0 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have d21 : d 2 - d 1 ≠ 0 := sub_ne_zero.2 (hd.ne (by decide))
  have hs : ∀ c : K, Matrix.diagonal d - Matrix.scalar (Fin 3) c = Matrix.diagonal fun i => d i - c := fun c => by
    rw [Matrix.scalar_apply, Matrix.diagonal_sub]
  simp only [hs, Matrix.diagonal_mul_diagonal] at h0 h1 h2
  have e00 := congrFun (congrFun h0 0) 0
  have e10 := congrFun (congrFun h0 1) 0
  have e20 := congrFun (congrFun h0 2) 0
  have e11 := congrFun (congrFun h1 1) 1
  have e21 := congrFun (congrFun h2 2) 1
  have e22 := congrFun (congrFun h2 2) 2
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, d01, d02, d12, d10, d20, d21, sub_eq_zero] at e00 e10 e20 e11 e21 e22
  constructor
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | assumption
  · intro a
    fin_cases a <;> assumption
private theorem conjugate_representation_mat {R D : Type} [CommRing R] [Group D] (r : D →* GG 3 R) (h : GL (Fin 3) R) (g : D)
    (hg : (r g).right = 1) : (conjBy h⁻¹ r g).mat =
      ((h⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) * (r g).mat * h := by
  simp [conjBy, GG.mat, hg]
private theorem padic_int_ringHom_injective {l : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K] (φ : ℤ_[l] →+* K) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h0
  rw [PadicInt.unitCoeff_spec h0, map_mul, map_pow, map_natCast] at hx
  exact mul_ne_zero ((Units.isUnit _).map φ).ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) hx
private theorem exists_inertia_distinct_characters {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
    (D : Dat3 l O) (K : Type) [Field K] [CharZero K] [Algebra O K] :
    ∃ s ∈ Iq l, Function.Injective fun a => algebraMap O K (UpperTheory.V.UnitaryThreeInertia.psi D.Ψ a s) := by
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := ((cycInertia l).2 D.τ.ker D.τ_open).2
  refine ⟨s, hs2, ?_⟩
  let φ : ℤ_[l] →+* K := (algebraMap O K).comp (algebraMap ℤ_[l] O)
  let t : Kˣ := Units.map (algebraMap O K : O →* K) (D.Ψ s)
  have ht : t = Units.map (φ : ℤ_[l] →* K) (cyc l l s) ^ D.e := by
    have h1 : D.τ s = 1 := hs1
    simp only [t]
    rw [D.Ψ_I s hs2, h1, mul_one, map_pow]
    rfl
  have hinf : ¬ IsOfFinOrder t := by
    rw [ht]
    intro h
    have h2 := h.of_pow (by have := D.e_pos; omega)
    exact hs ((Function.Injective.isOfFinOrder_iff (f := Units.map (φ : ℤ_[l] →* K))
      (Units.map_injective (padic_int_ringHom_injective φ))).1 h2)
  have e : ∀ a, algebraMap O K (UpperTheory.V.UnitaryThreeInertia.psi D.Ψ a s) = ((t ^ wt1 a : Kˣ) : K) := fun a =>
    congrArg Units.val (map_zpow (Units.map (algebraMap O K : O →* K)) (D.Ψ s) (wt1 a))
  intro a b hab
  simp only [e] at hab
  have h3 := injective_zpow_iff_not_isOfFinOrder.2 hinf (Units.ext hab)
  simp only [wt1] at h3
  exact Fin.ext (by omega)
end UpperTheory.V.Loc
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
namespace UpperTheory.V.Loc
theorem _root_.solution :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ) (K : Type) [Field K] [CharZero K] [Algebra O K] (r : GQ l →* GG 3 K), D.On U r → (∃ h, UpperTheory.V.UnitaryThreeInertia.TriIn D.η D.Ψ (Iq l) r h) ∧ ∀ h h', UpperTheory.V.UnitaryThreeInertia.TriIn D.η D.Ψ (Iq l) r h → UpperTheory.V.UnitaryThreeInertia.TriIn D.η D.Ψ (Iq l) r h' → ∀ a b, wt a b < 0 → ((h⁻¹ * h' : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) a b = 0 := by
  intro hP l _ O _ _ _ _ _ _ _ D U K _ _ _ r hr
  obtain ⟨hch, hpr⟩ := UpperTheory.V.Loc.lemma2a hP D U K r hr
  have hm : ∀ g, D.η g = 1 → (r g).right = 1 := by
    obtain ⟨f, rfl, -⟩ := hr
    exact fun g hg => (U.r.hasMult g).trans hg
  obtain ⟨s, hs, hd⟩ := exists_inertia_distinct_characters D K
  have hηs := D.η_unr s hs
  constructor
  · obtain ⟨h, hh⟩ := diagonalize_three_by_three_split _ hd _ (hch s hs)
    have hc : ∀ (A : Matrix (Fin 3) (Fin 3) K) (c : K),
        ((h⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * A * (h : Matrix (Fin 3) (Fin 3) K) - Matrix.scalar _ c =
          ((h⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * (A - Matrix.scalar _ c) * (h : Matrix (Fin 3) (Fin 3) K) := by
      intro A c
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (Matrix.scalar _ c),
        Matrix.scalar_commute c (fun _ => Commute.all _ _), ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have hc3 : ∀ A B C : Matrix (Fin 3) (Fin 3) K, A * B * C = 0 →
        (((h⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * A * (h : Matrix (Fin 3) (Fin 3) K)) *
          (((h⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * B * (h : Matrix (Fin 3) (Fin 3) K)) *
          (((h⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * C * (h : Matrix (Fin 3) (Fin 3) K)) = 0 := by
      intro A B C h0
      have : ∀ Y : Matrix (Fin 3) (Fin 3) K,
          (h : Matrix (Fin 3) (Fin 3) K) * (((h⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * Y) = Y :=
        fun Y => by rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      simp only [Matrix.mul_assoc, this]
      rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, h0, Matrix.zero_mul, Matrix.mul_zero]
    have hI : ∀ x ∈ Iq l, (∀ a b, wt a b < 0 → (conjBy h⁻¹ r x).mat a b = 0) ∧
        ∀ a, (conjBy h⁻¹ r x).mat a a = algebraMap O K (UpperTheory.V.UnitaryThreeInertia.psi D.Ψ a x) := by
      intro x hx
      rw [conjugate_representation_mat r h x (hm x (D.η_unr x hx))]
      refine three_eigenvalue_product_zero _ (fun a => algebraMap O K (UpperTheory.V.UnitaryThreeInertia.psi D.Ψ a x)) hd _ ?_ ?_ ?_
      · rw [← hh, hc, hc, hc]
        exact hc3 _ _ _ (hpr ![x, s, s] fun a => by fin_cases a <;> assumption)
      · rw [← hh, hc, hc, hc]
        exact hc3 _ _ _ (hpr ![s, x, s] fun a => by fin_cases a <;> assumption)
      · rw [← hh, hc, hc, hc]
        exact hc3 _ _ _ (hpr ![s, s, x] fun a => by fin_cases a <;> assumption)
    refine ⟨h, fun g hg => ?_, fun x hx _ => (hI x hx).2⟩
    have hx : g * s * g⁻¹ ∈ Iq l := (iqBasic l).1.conj_mem s hs g
    have hr1 : ∀ x, D.η x = 1 → (conjBy h⁻¹ r x).right = 1 := fun x hx => by simp [conjBy, hm x hx]
    have hmul : ∀ x y, D.η x = 1 →
        (conjBy h⁻¹ r (x * y)).mat = (conjBy h⁻¹ r x).mat * (conjBy h⁻¹ r y).mat := fun x y hx => by
      rw [map_mul]
      simp only [GG.mat, SemidirectProduct.mul_left, hr1 x hx, sgnAct_one, Units.val_mul]
    refine commuting_upper_triangular_distinct _ hd (conjBy h⁻¹ r (g * s * g⁻¹)).mat _ (conjBy h⁻¹ r s).mat ?_ (hI _ hx).1 (hI s hs).1
      (fun a => ?_) (hI s hs).2
    · rw [← hmul _ _ (D.η_unr _ hx), ← hmul _ _ hg, inv_mul_cancel_right]
    · rw [(hI _ hx).2]
      simp only [UpperTheory.V.UnitaryThreeInertia.psi, map_mul, map_inv, mul_inv_cancel_comm]
  · intro h h' H H'
    refine commuting_upper_triangular_distinct _ hd (conjBy h⁻¹ r s).mat _ (conjBy h'⁻¹ r s).mat ?_ (H.tri s hηs) (H'.tri s hηs)
      (H.ine s hs hηs) (H'.ine s hs hηs)
    rw [conjugate_representation_mat r h s (hm s hηs), conjugate_representation_mat r h' s (hm s hηs), Units.val_mul]
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
end UpperTheory.V.Loc
