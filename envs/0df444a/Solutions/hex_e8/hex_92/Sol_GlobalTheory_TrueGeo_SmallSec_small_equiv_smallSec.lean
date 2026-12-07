-- Prove2me | solution 1 for GlobalTheory.TrueGeo.SmallSec.small_equiv_smallSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:09:40.90992+00:00
-- url     : https://prove2.me/submissions/cb697a3d-bdd7-4689-9fdc-13fa27922ac0

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_bf.hex_57.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_of_points
import Theorems.hex_42.hex_17.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_iff
import Theorems.hex_ec.hex_de.Thm_GlobalTheory_TrueGeo_SmallSec_mem_secs_iff
import Theorems.hex_a9.hex_ee.Thm_GlobalTheory_TrueGeo_SmallSec_nrmInf_eq
import Theorems.hex_57.hex_71.Thm_GlobalTheory_TrueGeo_SmallSec_nrmFin_eq
import Theorems.hex_d9.hex_96.Thm_GlobalTheory_TrueGeo_SmallSec_exists_lift
import Theorems.hex_5b.hex_4e.Thm_GlobalTheory_TrueGeo_SmallSec_isRatSec_pow
import Theorems.hex_a9.hex_05.Thm_GlobalTheory_TrueGeo_SmallSec_exists_isRatSec_of_pull
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_9b.hex_7e.Thm_GlobalTheory_Cartier_presents_divOfRatSec
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f8.hex_50.Thm_GlobalTheory_ProjVar_CxExt_lift_of
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_ProjVar_CxExt_map_of
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_17.hex_15.Thm_GlobalTheory_TrueGeo_SmallSec_asIdeal_p_gen
import Theorems.hex_48.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_surjective
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_e7.hex_6b.Thm_GlobalTheory_TrueGeo_SmallSec_mem_range_j
import Theorems.hex_5d.hex_5a.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_fnMap_iff
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnMap
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnOf
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_9f.hex_8f.Thm_GlobalTheory_Weight_nsq_eq
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_35.hex_3d.Thm_P2M_GlobalTheory_Weight_zpow___49dc4175e59e
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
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
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.ProjVar.CxExt.lift_of
attribute [local simp] GlobalTheory.ProjVar.CxExt.map_of
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]
variable {C : CxSt F} {Y : Var F} (A : Adl C Y) {k τ : ℕ} {f : Y.Fn}
set_option maxHeartbeats 1600000
namespace GlobalTheory.TrueGeo.SmallSec
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F)
    (A : Adl C Y) (M : TrueGeo.Model Y) (L : HermLB M.p) (k : ℕ+), A.Induced M L k 0 →
    Geo.Tor.IsNormalScheme M.X → ∀ τ : ℕ, Nonempty (A.small (τ * k * A.n) ≃ (L.pow τ).smallSec) := by
  intro F _ _ C Y A M L k ⟨_, r, hr, hinf, hfin⟩ hN τ
  have := M.ar.isIntegral
  have := isPreimmersion_j M
  have : LocallyOfFiniteType M.p := by
    obtain ⟨N, c, hc, h⟩ := M.ar.isProjOver
    have := isProper_str (𝓞 F) N
    rw [← h]
    infer_instance
  have hη := j_gen_specializes M
  obtain ⟨r', hr', e'⟩ := exists_isRatSec_of_pull M.j hη hr.isRatSec
  have hP := presents_divOfRatSec (L.pow τ).isLB (isRatSec_pow hr' τ)
  have hmem {x : Y.X} {c : PUnit → L.B.ι} (h : M.j x ∈ L.B.U (c PUnit.unit)) :
      x ∈ (L.B.pull M.j).U c := Set.mem_iInter.2 fun _ => h
  have hpow {x : M.X} {c : PUnit → L.B.ι} :
      x ∈ (lbPow L.B τ).U c ↔ x ∈ L.B.U (c PUnit.unit) :=
    ⟨fun h => Set.mem_iInter.1 h PUnit.unit, fun h => Set.mem_iInter.2 fun _ => h⟩
  have hmap (t : M.X.functionField) (c : PUnit → L.B.ι) : fnMap M.j hη t * (r c : Y.Fn) ^ τ =
      fnMap M.j hη (t * (r' (c PUnit.unit) ^ τ : M.X.functionFieldˣ)) := by
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow, e' c]
  have hreg (t : M.X.functionField) (x : Y.X) (c : PUnit → L.B.ι)
      (h : M.j x ∈ L.B.U (c PUnit.unit)) :
      RegAt x (fnMap M.j hη t * (eqn A.D x : Y.Fn) ^ (τ * k)) ↔
        RegAt (M.j x) (t * (r' (c PUnit.unit) ^ τ : M.X.functionFieldˣ)) := by
    rw [regAt_iff (u := eqn A.D x) (A.D.exists_isEqn x).choose_spec (hr.isEqn c x (hmem h)), hmap, regAt_fnMap_iff]
  have hF (t : M.X.functionField) (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y)
      (yt : Sp e.O ⟶ M.X) (c : PUnit → L.B.ι) (h : spMap e.O.subtype ≫ yt = y.1 ≫ M.j)
      (hc : ⊤ ≤ yt ⁻¹ᵁ L.B.U (c PUnit.unit))
      (ht : RegAt (M.j (below y.1)) (t * (r' (c PUnit.unit) ^ τ : M.X.functionFieldˣ))) :
      A.nrmFin v (τ * k * A.n) (fnMap M.j hη t) e y = e.w (valAt (spMap e.O.subtype ≫ yt)
        (t * (r' (c PUnit.unit) ^ τ : M.X.functionFieldˣ))) := by
    have h₁ : M.j (below y.1) ∈ L.B.U (c PUnit.unit) := by
      change below (y.1 ≫ M.j) ∈ _
      rw [← h]
      exact hc (x := spMap e.O.subtype (IsLocalRing.closedPoint _)) trivial
    rw [nrmFin_eq A e y (hr.isEqn c _ (hmem h₁)) (by simpa using hfin v e y yt c h hc)
      (by rwa [hmap, regAt_fnMap_iff]), hmap, valAt_fnMap _ _ _ ht, h]
  have hI (s : (L.pow τ).B.Sec) (σ : F →+* ℂ) (y : Pts Y σ)
      (y' : CxPts M.p (σ.comp (algebraMap (𝓞 F) F))) (h : y'.1 = y.1 ≫ M.j) :
      A.nrmInf σ (τ * k * A.n) (fnMap M.j hη (hP.rat s)) y ≤ 1 ↔
        ((L.pow τ).φ _).nsq (CxPts.secVal M.p _ s) y' ≤ 1 := by
    obtain ⟨i, hi⟩ := exists_chart L.isLB (M.j (under y))
    let c : PUnit → L.B.ι := fun _ => i
    have h₁ : below (y.1 ≫ M.j) ∈ (lbPow L.B τ).U c := hpow.2 hi
    have h₂ := hP.rat_mul s c (gen_mem h₁)
    have h₃ : RegAt (M.j (below y.1)) (hP.rat s * (r' (c PUnit.unit) ^ τ : M.X.functionFieldˣ)) :=
      h₂ ▸ regAt_fnOf h₁ _ _
    have h₄ : y' ∈ CxPts.ptsIn M.p _ ((lbPow L.B τ).U c) := CxPts.mem_ptsIn.2 (h ▸ h₁)
    rw [nrmInf_eq A σ y (hr.isEqn c _ (hmem hi)) (fun f => hinf σ y y' c f h (hmem hi))
      (by rwa [hmap, regAt_fnMap_iff]), hmap, valAt_fnMap _ _ _ h₃, Real.sqrt_le_left zero_le_one, one_pow,
      Weight.nsq_eq _ (CxPts.secVal_mem s) h₄]
    refine iff_of_eq (congrArg (· ≤ (1 : ℝ)) (congrArg₂ (fun a b => ‖a‖ ^ 2 * Real.exp (-b)) ?_ ?_))
    · refine (congrArg _ h₂).trans ((valAt_fnOf h₁ _ _).trans ?_)
      rw [← h]
      rfl
    · exact ((L.φ _).zpow_φ τ c y').symm
  have hto (s : (L.pow τ).smallSec) : fnMap M.j hη (hP.rat s.1) ∈ A.small (τ * k * A.n) := by
    have h₀ (x : M.X) (c : PUnit → L.B.ι) (h : x ∈ L.B.U (c PUnit.unit)) :
        RegAt x (hP.rat s.1 * (r' (c PUnit.unit) ^ τ : M.X.functionFieldˣ)) :=
      hP.rat_mul s.1 c (gen_mem (hpow.2 h)) ▸ regAt_fnOf (hpow.2 h) _ _
    refine ⟨(mem_secs_iff A).2 fun x => ?_, fun σ y => ?_, fun v e y => ?_⟩
    · obtain ⟨i, hi⟩ := exists_chart L.isLB (M.j x)
      exact (hreg _ x (fun _ => i) hi).2 (h₀ _ (fun _ => i) hi)
    · exact (hI s.1 σ y ⟨y.1 ≫ M.j, by
        rw [Category.assoc, M.pb.w, ← Category.assoc, y.2, ← Spec.map_comp]; rfl⟩ rfl).2 (s.2 _ _)
    · obtain ⟨yt, h⟩ := exists_lift M e y
      obtain ⟨i, hi⟩ := exists_chart L.isLB (yt (IsLocalRing.closedPoint e.O))
      have h₁ : ⊤ ≤ yt ⁻¹ᵁ (lbPow L.B τ).U fun _ => i := (Points.le_preimage_iff _ _).2 (hpow.2 hi)
      have h₂ : below (spMap e.O.subtype ≫ yt) ∈ (lbPow L.B τ).U fun _ => i :=
        h₁ (x := spMap e.O.subtype (IsLocalRing.closedPoint _)) trivial
      have h₃ : below (y.1 ≫ M.j) ∈ (lbPow L.B τ).U fun _ => i := h ▸ h₂
      rw [hF _ v e y yt (fun _ => i) h ((Points.le_preimage_iff _ _).2 hi) (h₀ _ _ (hpow.1 h₃))]
      refine (e.mem_O _).1 ?_
      have h₄ := (congrArg (valAt (spMap e.O.subtype ≫ yt))
        (hP.rat_mul s.1 (fun _ => i) (gen_mem h₂))).trans ((valAt_fnOf h₂ _ _).trans
          (Points.valR_spMap_comp _ _ _ h₁ _))
      exact h₄ ▸ Subtype.coe_prop _
  refine ⟨(Equiv.ofBijective (fun s => (⟨_, hto s⟩ : A.small (τ * k * A.n))) ⟨fun s s' h => Subtype.ext (hP.rat_injective
    ((fnMap M.j hη).injective (congrArg Subtype.val h))), ?_⟩).symm⟩
  rintro ⟨f, hf, h₁, h₂⟩
  obtain ⟨t, rfl⟩ := fnMap_surjective M.j hη f
  have h₀ (x : Y.X) (c : PUnit → L.B.ι) (h : M.j x ∈ L.B.U (c PUnit.unit)) :=
    (hreg t x c h).1 ((mem_secs_iff A).1 hf x)
  obtain ⟨s, rfl⟩ := hP.exists_rat_eq (f := t) (CartierDiv.mem_sections.2 fun x => by
    obtain ⟨c, hc⟩ := exists_chart (L.pow τ).isLB x
    refine ⟨_, hP.isEqn c x hc, regAt_of_points M.p hN (asIdeal_p_gen M) (L.B.U (c PUnit.unit)) _
      (fun z hz h => ?_) (fun v e yt h hyt => ?_) x (hpow.1 hc)⟩
    · obtain ⟨z, rfl⟩ := mem_range_j M h
      exact h₀ z c hz
    · let y : AlgPt Y := ⟨M.pb.lift _ _ h, M.pb.lift_snd _ _ _⟩
      have e₁ : spMap e.O.subtype ≫ yt = y.1 ≫ M.j := (M.pb.lift_fst _ _ h).symm
      have e₂ : below (y.1 ≫ M.j) ∈ L.B.U (c PUnit.unit) :=
        e₁ ▸ hyt (x := spMap e.O.subtype (IsLocalRing.closedPoint _)) trivial
      exact (hF t v e y yt c e₁ hyt (h₀ _ c e₂)).ge.trans (h₂ v e y))
  refine ⟨⟨s, fun σ' y' => ?_⟩, rfl⟩
  have hσ : Function.Injective σ' := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine Ideal.eq_bot_of_comap_eq_bot (R := ℤ) ?_
    rw [RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
    exact RingHom.injective_int _
  obtain ⟨σ, rfl⟩ : ∃ σ : F →+* ℂ, σ' = σ.comp (algebraMap (𝓞 F) F) :=
    ⟨IsFractionRing.lift hσ, RingHom.ext fun a => (IsFractionRing.lift_algebraMap hσ a).symm⟩
  have w : y'.1 ≫ M.p = spMap σ ≫ spMap (algebraMap (𝓞 F) F) := by
    rw [y'.2, ← Spec.map_comp]; rfl
  exact (hI s σ ⟨M.pb.lift _ _ w, M.pb.lift_snd _ _ _⟩ y' (M.pb.lift_fst _ _ w).symm).1 (h₁ _ _)
end GlobalTheory.TrueGeo.SmallSec
