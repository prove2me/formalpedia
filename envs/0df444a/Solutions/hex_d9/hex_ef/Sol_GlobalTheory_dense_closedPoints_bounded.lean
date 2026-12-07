-- Prove2me | solution 1 for GlobalTheory.dense_closedPoints_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:48:59.8325+00:00
-- url     : https://prove2.me/submissions/27a8eaf8-f246-4561-8c7e-398a2ba63a54

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherCoordinatesSInfRootsOfUnityEqBot
import Definitions.hex_2d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootLeMaxOneSumNormCoeff
import Definitions.hex_f8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricRootLe
import Definitions.hex_38.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseFromSpecImageOfSInfAsIdealEqBot
import Definitions.hex_76.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedFromSpecOfIsMaximal
import Definitions.hex_9f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportSumLogMaxOneAdicAbv
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WAddLeMax
import Definitions.hex_c2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeRestrictAffineOpen
import Definitions.hex_0e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermTopStalkClosedPointTo
import Definitions.hex_9a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensePointsRegularBoundedValues
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_42.hex_36.Thm_GlobalTheory_CxPts_mem_ptsIn_basicOpen
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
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
import Theorems.hex_0f.hex_e5.Thm_GlobalTheory_ProjVar_Var_finiteType_restrict_affineOpen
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
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_cb.hex_e0.Thm_GlobalTheory_TrueGeo_AlgPtHom_exists_evalHom
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_bf.hex_65.Thm_GlobalTheory_VarPts_isClosed_fromSpec_of_isMaximal
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_b2.hex_d8.Thm_GlobalTheory_dense_fromSpec_image_of_sInf_asIdeal_eq_bot
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_exists_noether_coordinates_sInf_rootsOfUnity_eq_bot
import Theorems.hex_49.hex_3d.Thm_GlobalTheory_finite_support_sum_log_max_one_adicAbv
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_2c.hex_10.Thm_GlobalTheory_norm_root_le_max_one_sum_norm_coeff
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
import Theorems.hex_18.hex_93.Thm_GlobalTheory_ultrametric_root_le
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (N : ℕ) (f : Fin N → Y.Fn),
  (∃ U : Y.X.Opens, (U : Set Y.X).Nonempty ∧ ∀ x ∈ U, ∀ i, RegAt x (f i)) →
  ∃ S : Set Y.X, (∀ x ∈ S, IsClosed ({x} : Set Y.X)) ∧ Dense S ∧ (∀ x ∈ S, ∀ i, RegAt x (f i)) ∧
    ∃ (a : ℝ) (b : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support b).Finite ∧ ∀ x ∈ S,
      (∀ (σ : F →+* ℂ) (z : Pts Y σ), under z = x → ∀ i, ‖ratVal (f i) z‖ ≤ a) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), below y.1 = x → ∀ i,
        e.w (valAt y.1 (f i)) ≤ Real.exp (b v)) := by
  classical
  intro F _ _ Y N f ⟨U, ⟨x₀, hx₀⟩, hU⟩
  obtain ⟨V, hVa, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 Y.X.isBasis_affineOpens hx₀
  have hV : IsAffineOpen V := hVa
  have hgV : genericPoint Y.X ∈ V := gen_mem hxV
  haveI : Nonempty V := ⟨⟨x₀, hxV⟩⟩
  let ρ : F →+* Γ(Y.X, V) :=
    (Y.X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp (algebraMap F Γ(Y.X, ⊤))
  letI : Algebra F Γ(Y.X, V) := ρ.toAlgebra
  haveI : Algebra.FiniteType F Γ(Y.X, V) := GlobalTheory.ProjVar.Var.finiteType_restrict_affineOpen F Y V hV
  choose g hg using fun i => exists_fnOf_eq hgV (fun x hx => hU x (hVU hx) i)
  obtain ⟨d, t, hint, hinf⟩ := GlobalTheory.exists_noether_coordinates_sInf_rootsOfUnity_eq_bot F Γ(Y.X, V)
  choose p hpm hp0 using fun i => hint (g i)
  let M : Set (PrimeSpectrum Γ(Y.X, V)) :=
    {m | m.asIdeal.IsMaximal ∧ ∀ j, ∃ n : ℕ, 0 < n ∧ t j ^ n - 1 ∈ m.asIdeal}
  have hmemV : ∀ m : PrimeSpectrum Γ(Y.X, V), hV.fromSpec m ∈ V := fun m =>
    (hV.range_fromSpec ▸ ⟨m, rfl⟩ : hV.fromSpec m ∈ (V : Set Y.X))
  have hvan : ∀ m : PrimeSpectrum Γ(Y.X, V), ∀ b ∈ m.asIdeal, hV.fromSpec m ∉ Y.X.basicOpen b := by
    intro m b hb h
    have h' : m ∈ hV.fromSpec ⁻¹ᵁ Y.X.basicOpen b := h
    rw [hV.fromSpec_preimage_basicOpen] at h'
    exact h' hb
  have hpush : ∀ (K : Type) [Field K] (φ : Γ(Y.X, V) →+* K) (i : Fin N),
      (p i).eval₂ (MvPolynomial.eval₂Hom (φ.comp ρ) (fun j => φ (t j))) (φ (g i)) = 0 := by
    intro K _ φ i
    have e : φ.comp (MvPolynomial.aeval t).toRingHom =
        MvPolynomial.eval₂Hom (φ.comp ρ) (fun j => φ (t j)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [MvPolynomial.aeval_C]; rfl
      · intro j; simp
    have := congrArg φ (hp0 i)
    rw [Polynomial.hom_eval₂, map_zero, e] at this
    exact this
  have hroot : ∀ (K : Type) [Field K] (φ : Γ(Y.X, V) →+* K) (m : PrimeSpectrum Γ(Y.X, V)),
      m ∈ M → (∀ b ∈ m.asIdeal, φ b = 0) → ∀ j, ∃ n : ℕ, n ≠ 0 ∧ φ (t j) ^ n = 1 := by
    intro K _ φ m hm hφ j
    obtain ⟨n, hn, hmem⟩ := hm.2 j
    refine ⟨n, hn.ne', ?_⟩
    have := hφ _ hmem
    rw [map_sub, map_pow, map_one, sub_eq_zero] at this
    exact this
  let Cs : Finset F := Finset.univ.biUnion fun i => (Finset.range (p i).natDegree).biUnion fun l =>
    ((p i).coeff l).support.image fun s => ((p i).coeff l).coeff s
  have hCs : ∀ i, ∀ l < (p i).natDegree, ∀ s ∈ ((p i).coeff l).support,
      ((p i).coeff l).coeff s ∈ Cs := by
    intro i l hl s hs
    simp only [Cs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_image]
    exact ⟨i, l, hl, s, hs, rfl⟩
  let bb : HeightOneSpectrum (𝓞 F) → ℝ := fun v =>
    ∑ c ∈ Cs, Real.log (max 1 (NumberField.HeightOneSpectrum.adicAbv F v c))
  let T : Fin N → ℝ := fun i => ∑ l ∈ Finset.range (p i).natDegree, ∑ s ∈ ((p i).coeff l).support,
    ∑ τ : F →+* ℂ, ‖τ (((p i).coeff l).coeff s)‖
  have hT : ∀ i, 0 ≤ T i := fun i => by positivity
  let aa : ℝ := 1 + ∑ i, T i
  refine ⟨hV.fromSpec '' M, ?_, ?_, ?_, aa, bb, GlobalTheory.finite_support_sum_log_max_one_adicAbv F Cs, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩; exact GlobalTheory.VarPts.isClosed_fromSpec_of_isMaximal F Y V hV m hm.1
  · refine GlobalTheory.dense_fromSpec_image_of_sInf_asIdeal_eq_bot Y.X V hV ⟨x₀, hxV⟩ M ?_
    convert hinf using 2
    ext I; constructor
    · rintro ⟨m, hm, rfl⟩; exact hm
    · intro hI; exact ⟨⟨I, hI.1.isPrime⟩, hI, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩ i
    exact hU _ (hVU (hmemV m)) i
  rintro _ ⟨m, hm, rfl⟩
  refine ⟨fun σ z hz i => ?_, fun v e y hy i => ?_⟩
  · have hzV : z ∈ GlobalTheory.CxPts.ptsIn Y.str σ V := GlobalTheory.CxPts.mem_ptsIn.2 (show under z ∈ V from hz ▸ hmemV m)
    let φ := GlobalTheory.CxPts.evHom hzV
    have hφ : ∀ b ∈ m.asIdeal, φ b = 0 := by
      intro b hb
      by_contra h0
      rw [← GlobalTheory.CxPts.ev_eq hzV] at h0
      have := GlobalTheory.CxPts.mem_ptsIn.1 ((GlobalTheory.CxPts.mem_ptsIn_basicOpen hzV b).2 h0)
      exact hvan m b hb (hz ▸ this)
    have hζ : ∀ j, ‖φ (t j)‖ ≤ 1 := by
      intro j
      obtain ⟨n, hn, h1⟩ := hroot ℂ φ m hm hφ j
      have h2 : ‖φ (t j)‖ ^ n = 1 := by rw [← norm_pow, h1, norm_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h2).le
    rw [← hg i, ratVal_fnOf hzV, GlobalTheory.CxPts.ev_eq hzV]
    have hb := GlobalTheory.norm_root_le_max_one_sum_norm_coeff (φ.comp ρ) (fun j => φ (t j)) hζ (p i) (hpm i) (φ (g i)) (hpush ℂ φ i)
    refine hb.trans (max_le (by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hT i; simp only [aa]; linarith) ?_)
    calc _ ≤ T i := by
          refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun s _ => ?_
          exact Finset.single_le_sum (f := fun τ : F →+* ℂ => ‖τ (((p i).coeff l).coeff s)‖)
            (fun τ _ => norm_nonneg _) (Finset.mem_univ (φ.comp ρ))
      _ ≤ ∑ i, T i := Finset.single_le_sum (fun i _ => hT i) (Finset.mem_univ i)
      _ ≤ aa := by simp only [aa]; linarith
  · obtain ⟨φ, hφv, hφ0, hφc⟩ := GlobalTheory.TrueGeo.AlgPtHom.exists_evalHom F Y V y (hy ▸ hmemV m)
    have hφ : ∀ b ∈ m.asIdeal, φ b = 0 := fun b hb => hφ0 b (hy ▸ hvan m b hb)
    have hζ : ∀ j, e.w (φ (t j)) ≤ 1 := by
      intro j
      obtain ⟨n, hn, h1⟩ := hroot _ φ m hm hφ j
      have h2 : e.w (φ (t j)) ^ n = 1 := by rw [← map_pow, h1, map_one]
      exact ((pow_eq_one_iff_of_nonneg (e.w.nonneg _) hn).1 h2).le
    have hbb : 0 ≤ bb v := Finset.sum_nonneg fun c _ => Real.log_nonneg (le_max_left _ _)
    rw [← hg i, hφv]
    refine GlobalTheory.ultrametric_root_le e.w (GlobalTheory.TrueGeo.Ext.w_add_le_max F v e) (φ.comp ρ) (fun j => φ (t j)) hζ (p i) (hpm i) (φ (g i))
      (hpush _ φ i) (Real.exp (bb v)) (Real.one_le_exp hbb) (fun l hl s hs => ?_)
    rw [RingHom.comp_apply]
    erw [hφc, e.w_alg]
    set c := ((p i).coeff l).coeff s
    have hpos : 0 < max 1 (NumberField.HeightOneSpectrum.adicAbv F v c) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    calc NumberField.HeightOneSpectrum.adicAbv F v c ≤ max 1 (NumberField.HeightOneSpectrum.adicAbv F v c) :=
          le_max_right _ _
      _ = Real.exp (Real.log (max 1 (NumberField.HeightOneSpectrum.adicAbv F v c))) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (bb v) := Real.exp_le_exp.2 (Finset.single_le_sum
          (f := fun c => Real.log (max 1 (NumberField.HeightOneSpectrum.adicAbv F v c)))
          (fun c _ => Real.log_nonneg (le_max_left _ _)) (hCs i l hl s hs))
end GlobalTheory
