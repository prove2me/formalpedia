-- Prove2me | solution 1 for GlobalTheory.NonDomVanish.eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:44:18.309062+00:00
-- url     : https://prove2.me/submissions/0edf670b-b06c-46cb-83ce-b27f0d42456b

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
import Theorems.hex_d2.hex_57.Thm_GlobalTheory_NonDomVanish_evR_frBor_univ
import Theorems.hex_09.hex_63.Thm_GlobalTheory_NonDomVanish_lowerTriangularTwoBlock_mul_weylTwoBlock_eq_transvection
import Theorems.hex_81.hex_a4.Thm_GlobalTheory_NonDomVanish_isUnit_det_trv
import Theorems.hex_8a.hex_8a.Thm_GlobalTheory_NonDomVanish_isUnit_det_weylTwoBlockMatrix
import Theorems.hex_08.hex_de.Thm_GlobalTheory_NonDomVanish_trv_map
import Theorems.hex_64.hex_97.Thm_GlobalTheory_NonDomVanish_weylTwoBlockMatrix_map_ringHom
import Theorems.hex_4c.hex_76.Thm_GlobalTheory_NonDomVanish_trv_zero
import Theorems.hex_be.hex_76.Thm_GlobalTheory_NonDomVanish_lowerTriangularTwoBlockMatrix_diag_apply
import Theorems.hex_41.hex_b1.Thm_GlobalTheory_NonDomVanish_lowerTriangularTwoBlockMatrix_apply_of_ne
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_NonDomVanish_famU_self
import Theorems.hex_1c.hex_8c.Thm_GlobalTheory_NonDomVanish_famU_of_ne
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_NonDomVanish_famU_map
import Theorems.hex_fb.hex_64.Thm_GlobalTheory_NonDomVanish_isUnit_det_famU
import Theorems.hex_e4.hex_e2.Thm_GlobalTheory_NonDomVanish_map_mul_alg
import Theorems.hex_29.hex_b5.Thm_GlobalTheory_NonDomVanish_famU_one
import Theorems.hex_da.hex_c3.Thm_GlobalTheory_NonDomVanish_famU_mul
import Theorems.hex_f0.hex_cb.Thm_GlobalTheory_NonDomVanish_poly_eq_zero_of_toLaurent_eq
import Theorems.hex_01.hex_95.Thm_GlobalTheory_NonDomVanish_eq_zero_of_field
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_93.hex_36.Thm_GlobalTheory_FlagTan_evR_eq
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_FlagTan_exists_frMap
import Theorems.hex_11.hex_e9.Thm_GlobalTheory_FlagTan_frMap_of_comp
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_FlagTan_fst_dir
import Theorems.hex_5c.hex_f0.Thm_GlobalTheory_FlagTan_snd_dir
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_8a.hex_06.Thm_GlobalTheory_Frames_frChg_calculus
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_e4.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Out_InhTate_map_map
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.FlagTan.fst_dir
attribute [local simp] GlobalTheory.FlagTan.snd_dir
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.NonDomVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open Classical
namespace GlobalTheory.NonDomVanish
theorem _root_.solution {e : Ix Dw → ℤ} {f : Rul Xo c} (hf : f ∈ secZ Xo c e) (τ₀ : E →+* ℂ)
    (a b : Fin (Dw.mult τ₀)) (hab : (b : ℕ) = a + 1) (hlt : e (some ⟨τ₀, a⟩) < e (some ⟨τ₀, b⟩)) : f = 0 := by
  have hne : a ≠ b := by intro h; rw [h] at hab; omega
  apply eq_zero_of_field hf
  intro L _ _ w
  obtain ⟨p, A, j, y₀, π, X, s, u, α, -, hj, hu, hα, -⟩ := GlobalTheory.FlagTan.exists_chart w w rfl
  obtain ⟨⟨hX, huniv⟩, u₀, hu₀, hchg⟩ := hu
  have calc4 := GlobalTheory.Frames.frChg_calculus E H Dw l Xo c
  let ι : L →ₐ[c.F] Polynomial L := IsScalarTower.toAlgHom c.F L (Polynomial L)
  let M1 : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) (Polynomial L) :=
    fun τ => (X τ).map (ι.comp α)
  have hM1 : ∀ τ, IsUnit (M1 τ).det := fun τ => by
    have := (hX τ).map (ι.comp α).toRingHom
    rwa [RingHom.map_det] at this
  let s1 : (Polynomial L)ˣ := Units.map ((ι.comp α) : A.R →* Polynomial L) s
  obtain ⟨α1, hα1, -⟩ := huniv (Polynomial L) (ι.comp (α.comp π))
    (fun τ => famU τ₀ (trv a b Polynomial.X) τ * M1 τ) s1
    (fun τ => by rw [Matrix.det_mul]; exact (isUnit_det_famU _ _ (isUnit_det_trv a b hne _) τ).mul (hM1 τ))
  obtain ⟨α2, hα2, -⟩ := huniv (Polynomial L) (ι.comp (α.comp π))
    (fun τ => famU τ₀ (weylTwoBlockMatrix a b Polynomial.X) τ * M1 τ) s1
    (fun τ => by rw [Matrix.det_mul]; exact (isUnit_det_famU _ _ (isUnit_det_weylTwoBlockMatrix a b hne _) τ).mul (hM1 τ))
  let ev0 : Polynomial L →ₐ[c.F] L := (Polynomial.aeval (0 : L)).restrictScalars c.F
  have hev0ι : ∀ q, ev0 (ι q) = q := fun q => by simp [ev0, ι]
  have hev0X : ev0 Polynomial.X = 0 := by simp [ev0]
  have hev : ev0.comp α1 = α := by
    obtain ⟨k, -, huq⟩ := huniv L (α.comp π) (fun τ => (X τ).map α) (Units.map (α : A.R →* L) s)
      (fun τ => by have := (hX τ).map α.toRingHom; rwa [RingHom.map_det] at this)
    have e1 := huq α ⟨rfl, fun τ => rfl, rfl⟩
    have e2 := huq (ev0.comp α1) ⟨?_, ?_, ?_⟩
    · exact e2.trans e1.symm
    · ext x
      have := congrArg (fun g => g x) hα1.1
      simp only [AlgHom.comp_apply] at this ⊢
      rw [this, hev0ι]
    · intro τ
      rw [show (ev0.comp α1 : A.R → L) = ev0 ∘ α1 from rfl, ← Matrix.map_map, hα1.2.1 τ, map_mul_alg,
        show (X τ).map α = ((X τ).map (ι.comp α)).map ev0 by rw [Matrix.map_map]; congr 1; funext x; simp [hev0ι]]
      rw [show (famU τ₀ (trv a b Polynomial.X) τ).map ev0 = 1 by
        rw [show (ev0 : Polynomial L → L) = (ev0.toRingHom : Polynomial L → L) from rfl, famU_map, trv_map]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hev0X, trv_zero, famU_one]]
      rw [one_mul]
    · show ev0 (α1 s) = α s
      rw [hα1.2.2]
      exact hev0ι _
  let tl : Polynomial L →ₐ[c.F] LaurentPolynomial L := (Polynomial.toLaurentAlg (R := L)).restrictScalars c.F
  let inv : LaurentPolynomial L →ₐ[c.F] LaurentPolynomial L :=
    ((LaurentPolynomial.invert (R := L)).toAlgHom).restrictScalars c.F
  have htl : ∀ q, tl q = Polynomial.toLaurent q := fun q => rfl
  have hinv : ∀ q, inv q = LaurentPolynomial.invert q := fun q => rfl
  have hinvι : ∀ q, inv (tl (ι q)) = tl (ι q) := fun q => by
    simp [htl, hinv, ι, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
  let β1 := tl.comp α1
  let β2 := inv.comp (tl.comp α2)
  have hβπ : ∀ x, β2 (π x) = β1 (π x) := fun x => by
    have e1 := congrArg (fun g => g x) hα1.1
    have e2 := congrArg (fun g => g x) hα2.1
    simp only [AlgHom.comp_apply] at e1 e2
    simp only [β1, β2, AlgHom.comp_apply, e1, e2, hinvι]
  have hβs : β2 s = β1 s := by
    simp only [β1, β2, AlgHom.comp_apply, hα1.2.2, hα2.2.2]
    exact hinvι _
  obtain ⟨z1, hz1⟩ := GlobalTheory.FlagTan.exists_frMap β1 u
  obtain ⟨z2, hz2⟩ := GlobalTheory.FlagTan.exists_frMap β2 u
  obtain ⟨w0, hw0⟩ := GlobalTheory.FlagTan.exists_frMap (β1.comp π) y₀
  have hw1 : FrMap β1 u₀ w0 := GlobalTheory.FlagTan.frMap_of_comp hu₀ hw0 (fun _ => rfl)
  have hw2 : FrMap β2 u₀ w0 := GlobalTheory.FlagTan.frMap_of_comp hu₀ hw0 (fun x => hβπ x)
  have c1 := ((calc4 A.R).2.2.1 _ β1 X s u₀ u w0 z1 hchg hw1).1 hz1
  have c2 := ((calc4 A.R).2.2.1 _ β2 X s u₀ u w0 z2 hchg hw2).1 hz2
  let Tu : (LaurentPolynomial L)ˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
  let Bf : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) (LaurentPolynomial L) :=
    fun τ => famU τ₀ (lowerTriangularTwoBlockMatrix a b (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))) τ
  have hN : ∀ τ, (((X τ).map (ι.comp α)).map tl).map inv = ((X τ).map (ι.comp α)).map tl := fun τ => by
    simp only [Matrix.map_map]
    congr 1
    funext x
    exact hinvι _
  have hmat : ∀ τ, Bf τ * (X τ).map β2 = (X τ).map β1 := fun τ => by
    have e1 : (X τ).map β1 = ((X τ).map α1).map tl := by rw [Matrix.map_map]; rfl
    have e2 : (X τ).map β2 = (((X τ).map α2).map tl).map inv := by rw [Matrix.map_map, Matrix.map_map]; rfl
    rw [e1, e2, hα1.2.1 τ, hα2.2.1 τ, map_mul_alg, map_mul_alg, map_mul_alg, hN]
    rw [show ((famU τ₀ (weylTwoBlockMatrix a b Polynomial.X) τ).map tl).map inv =
        famU τ₀ (weylTwoBlockMatrix a b (LaurentPolynomial.T (-1))) τ by
      rw [show (tl : Polynomial L → LaurentPolynomial L) = (tl.toRingHom : Polynomial L → LaurentPolynomial L) from rfl,
        show (inv : LaurentPolynomial L → LaurentPolynomial L) =
          (inv.toRingHom : LaurentPolynomial L → LaurentPolynomial L) from rfl, famU_map, famU_map, weylTwoBlockMatrix_map_ringHom, weylTwoBlockMatrix_map_ringHom]
      simp [htl, hinv, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]]
    rw [show (famU τ₀ (trv a b Polynomial.X) τ).map tl = famU τ₀ (trv a b (LaurentPolynomial.T 1)) τ by
      rw [show (tl : Polynomial L → LaurentPolynomial L) = (tl.toRingHom : Polynomial L → LaurentPolynomial L) from rfl,
        famU_map, trv_map]
      simp [htl, Polynomial.toLaurent_X]]
    rw [← mul_assoc, famU_mul, lowerTriangularTwoBlock_mul_weylTwoBlock_eq_transvection a b hne _ _ (by rw [← LaurentPolynomial.T_add]; simp)]
  have c3 : FrChg Bf 1 z2 z1 := by
    refine ((calc4 (LaurentPolynomial L)).1 _ Bf _ 1 w0 z2 z1 c2).2 ?_
    rw [one_mul, hβs]
    convert c1 using 1
    funext τ
    exact hmat τ
  let t : Ix Dw → (LaurentPolynomial L)ˣ := fun k => Option.elim k 1
    (fun q => if q = ⟨τ₀, a⟩ then Tu else if q = ⟨τ₀, b⟩ then Tu⁻¹ else 1)
  have hba : ¬ (b < a) := by intro h; have := Fin.lt_def.1 h; omega
  have hdiag : ∀ (τ : E →+* ℂ) (i : Fin (Dw.mult τ)), Bf τ i i = (t (some ⟨τ, i⟩) : LaurentPolynomial L) := by
    intro τ i
    by_cases hτ : τ = τ₀
    · subst hτ
      simp only [Bf, famU_self, t, Option.elim, lowerTriangularTwoBlockMatrix_diag_apply a b hne]
      by_cases hia : i = a
      · subst hia; simp [Tu]
      · by_cases hib : i = b
        · subst hib; simp [hne, Ne.symm hne, Tu]
        · simp [hia, hib]
    · simp [Bf, famU_of_ne _ hτ, t, hτ]
  have hlow : ∀ (τ : E →+* ℂ) (i j : Fin (Dw.mult τ)), i < j → Bf τ i j = 0 := by
    intro τ i j hij
    by_cases hτ : τ = τ₀
    · subst hτ
      simp only [Bf, famU_self]
      refine lowerTriangularTwoBlockMatrix_apply_of_ne a b (LaurentPolynomial.T 1 : LaurentPolynomial L) (LaurentPolynomial.T (-1)) i j (ne_of_lt hij) ?_
      rintro ⟨rfl, rfl⟩
      exact hba hij
    · simp [Bf, famU_of_ne _ hτ, Matrix.one_apply, ne_of_lt hij]
  have hbor : FrBor t z2 z1 := ((calc4 (LaurentPolynomial L)).2.2.2 t z2 z1).2 ⟨Bf, hdiag, hlow, by simpa [t] using c3⟩
  have hw := evR_frBor_univ hj ⟨⟨hX, huniv⟩, u₀, hu₀, hchg⟩ hf hz2 hz1 hbor
  rw [GlobalTheory.FlagTan.evR_eq hf.1 hz1, GlobalTheory.FlagTan.evR_eq hf.1 hz2] at hw
  have hTu : ∀ n : ℤ, ((Tu ^ n : (LaurentPolynomial L)ˣ) : LaurentPolynomial L) = LaurentPolynomial.T n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [LaurentPolynomial.T_zero]
    | succ k ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]
    | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, LaurentPolynomial.T_add]; rfl
  have hsa : (some ⟨τ₀, a⟩ : Ix Dw) ≠ some ⟨τ₀, b⟩ := by
    intro h; simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h; exact hne h
  have hprod : ((∏ i, t i ^ e i : (LaurentPolynomial L)ˣ) : LaurentPolynomial L) =
      LaurentPolynomial.T (e (some ⟨τ₀, a⟩) - e (some ⟨τ₀, b⟩)) := by
    rw [Finset.prod_eq_mul (some ⟨τ₀, a⟩) (some ⟨τ₀, b⟩) hsa ?_ (by simp) (by simp)]
    · have hb' : (⟨τ₀, b⟩ : Σ τ : E →+* ℂ, Fin (Dw.mult τ)) ≠ ⟨τ₀, a⟩ := by
        intro h; simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h; exact hne h.symm
      simp only [t, Option.elim, if_true, hb', if_false, inv_zpow', Units.val_mul, hTu]
      rw [← LaurentPolynomial.T_add]; ring_nf
    · intro k _ hk
      rcases k with _ | q
      · simp [t]
      · have h1 : q ≠ ⟨τ₀, a⟩ := fun h => hk.1 (by rw [h])
        have h2 : q ≠ ⟨τ₀, b⟩ := fun h => hk.2 (by rw [h])
        simp [t, h1, h2]
  rw [hprod] at hw
  have h0 : α1 (f A u) = 0 := poly_eq_zero_of_toLaurent_eq (α1 (f A u)) (α2 (f A u)) _ (by omega) hw
  rw [GlobalTheory.FlagTan.evR_eq hf.1 hα, ← hev, AlgHom.comp_apply, h0, map_zero]
end GlobalTheory.NonDomVanish
