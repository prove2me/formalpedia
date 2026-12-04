-- Prove2me | solution 1 for GlobalTheory.HkIntegral.PullScalar.exists_units_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:30:03.379897+00:00
-- url     : https://prove2.me/submissions/22a33072-a455-4a74-b9ed-6bf162ee9af4

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SabMapOfIsoOfExtendGen
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_29.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModel
import Theorems.hex_f9.hex_76.Thm_GlobalTheory_HkIntegral_PullScalar_Rep_mul
import Theorems.hex_af.hex_9c.Thm_GlobalTheory_HkIntegral_PullScalar_Rep_zpow
import Theorems.hex_cf.hex_6d.Thm_GlobalTheory_HkIntegral_PullScalar_Rep_inv
import Theorems.hex_7b.hex_6a.Thm_GlobalTheory_HkIntegral_PullScalar_Rep_mono
import Theorems.hex_5b.hex_82.Thm_GlobalTheory_HkIntegral_PullScalar_Rep_iso
import Theorems.hex_db.hex_9f.Thm_GlobalTheory_HkIntegral_PullScalar_Rep_iso_pull
import Theorems.hex_ee.hex_71.Thm_GlobalTheory_HkIntegral_PullScalar_exists_units_of_rep
import Theorems.hex_5a.hex_b5.Thm_GlobalTheory_HkIntegral_PullScalar_rep_rigVal
import Theorems.hex_e6.hex_15.Thm_GlobalTheory_HkIntegral_PullScalar_rigVal_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_85.hex_60.Thm_GlobalTheory_IntegralGenerator_rigIso_iff
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_4e.hex_99.Thm_GlobalTheory_PairingLevels_Rep_zpow
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b2.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div_g
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.HkIntegral GlobalTheory.HkIntegral.PullScalar
open TopologicalSpace IsLocalRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.HkIntegral.PullScalar
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {X₀ : Scheme.{0}} {L₀ : LB X₀} (hL₀ : L₀.IsLB)
    {G G' : SAB H (Sp V)} {t t' : SAB H (Sp K)} {m₂ : SABMap t G (spMap (algebraMap V K))}
    {n₂ : SABMap t' G' (spMap (algebraMap V K))} {m₁ : t.G.left ⟶ X₀} {n₁ : t'.G.left ⟶ X₀}
    {w₁ : LB.Iso t.PP.L (L₀.pull m₁)} {w₁' : LB.Iso t'.PP.L (L₀.pull n₁)} {w₂ : LB.Iso t.PP.L (G.PP.L.pull m₂.φ)}
    {w₂' : LB.Iso t'.PP.L (G'.PP.L.pull n₂.φ)} (h₁ : PGen w₁) (h₁' : PGen w₁') (h₂ : RigIso m₂ w₂) (h₂' : RigIso n₂ w₂')
    {ψ : t.G.left ⟶ t'.G.left} {F : G.G.left ⟶ G'.G.left} (hψ : ψ ≫ n₂.φ = m₂.φ ≫ F) (eK : Sp K ⟶ t.G.left)
    (heK : eK = eSec t.G) (eψ : eK ≫ ψ = eSec t'.G) (eF : eSec G.G ≫ F = eSec G'.G) (k : ℤ)
    (b : L₀.ι → L₀.ι → PtUnit t.G.left) (hb : ∀ j j', Rep (m₁ ⁻¹ᵁ L₀.U j ⊓ ψ ⁻¹ᵁ n₁ ⁻¹ᵁ L₀.U j') (b j j'))
    (tb : ∀ (z : t.G.left) j j' i i', m₁ z ∈ L₀.U j → n₁ (ψ z) ∈ L₀.U j' → m₁ z ∈ L₀.U i → n₁ (ψ z) ∈ L₀.U i' →
      b j j' _ (𝟙 _) z = gm (𝟙 _ ≫ m₁) z _ (L₀.g j i) ^ k * gm ((𝟙 _ ≫ ψ) ≫ n₁) z _ (L₀.g j' i') ^ (-1 : ℤ) *
        b i i' _ (𝟙 _) z)
    (rb : ∀ (z : Sp K) κ κ', eK z ∈ t.PP.L.U κ → ψ (eK z) ∈ t'.PP.L.U κ' → ∃ j j', m₁ (eK z) ∈ L₀.U j ∧
      n₁ (ψ (eK z)) ∈ L₀.U j' ∧ b j j' _ eK z = (gw w₁ eK z j κ * rigVal t κ _ (𝟙 _) z) ^ k *
        (gw w₁' (eK ≫ ψ) z j' κ' * rigVal t' κ' _ (𝟙 _) z) ^ (-1 : ℤ))
    (ν' : G'.PP.L.ι) (ν : G.PP.L.ι) :
    ∃ B : Γ(G.G.left, F ⁻¹ᵁ G'.PP.L.U ν' ⊓ G.PP.L.U ν)ˣ, ∀ (z : t.G.left) j j' κ κ',
      m₂.φ z ∈ F ⁻¹ᵁ G'.PP.L.U ν' ⊓ G.PP.L.U ν → m₁ z ∈ L₀.U j → n₁ (ψ z) ∈ L₀.U j' → z ∈ t.PP.L.U κ →
      ψ z ∈ t'.PP.L.U κ' → gm m₂.φ z _ B = (b j j' _ (𝟙 _) z)⁻¹ * gw w₁ (𝟙 _) z j κ ^ k * (gw w₂ (𝟙 _) z ν κ ^ k)⁻¹ *
        (gw w₁' (𝟙 _ ≫ ψ) z j' κ')⁻¹ * gw w₂' (𝟙 _ ≫ ψ) z ν' κ' := by
  have pψ : ∀ z ν', F (m₂.φ z) ∈ G'.PP.L.U ν' → n₂.φ (ψ z) ∈ G'.PP.L.U ν' := fun z ν' =>
    (congrArg (fun q => q z ∈ G'.PP.L.U ν') hψ).mpr
  let P : LB G.G.left := LB.LinComb G.PP.L (fun _ : Fin 1 => 𝟙 _) fun _ => k
  let Q : LB G.G.left := LB.div (G'.PP.L.pull F) P
  have mQ : ∀ (i : Q.ι) z, z ∈ Q.U i → F z ∈ G'.PP.L.U (i.1 PUnit.unit) ∧ z ∈ G.PP.L.U (i.2 0) :=
    fun i z hz => ⟨mem_pull.1 hz.1, Set.mem_iInter.1 hz.2 0⟩
  let W : (t.PP.L.ι × t'.PP.L.ι) × L₀.ι × L₀.ι → t.G.left.Opens := fun κ =>
    (t.PP.L.U κ.1.1 ⊓ ψ ⁻¹ᵁ t'.PP.L.U κ.1.2) ⊓ (m₁ ⁻¹ᵁ L₀.U κ.2.1 ⊓ ψ ⁻¹ᵁ n₁ ⁻¹ᵁ L₀.U κ.2.2)
  obtain ⟨g₂, -⟩ := (IntegralGenerator.rigIso_iff _ _).1 h₂
  obtain ⟨g₂', -⟩ := (IntegralGenerator.rigIso_iff _ _).1 h₂'
  obtain ⟨B, hB⟩ := exists_units_of_rep G.G G.semi m₂.cart.1 (eK := eK)
    (heK ▸ m₂.cm.e_comm.trans (congrArg (· ≫ _) m₂.base)) (M := Q)
    (LB.isLB_div (pull_isLB G'.PP.isLB _) (LB.isLB_linComb G.PP.isLB _ _)) W
    (fun z => by
      obtain ⟨κ, hκ⟩ := exists_chart t.PP.isLB z
      obtain ⟨κ', hκ'⟩ := exists_chart t'.PP.isLB (ψ z)
      obtain ⟨j, hj⟩ := exists_chart hL₀ (m₁ z)
      obtain ⟨j', hj'⟩ := exists_chart hL₀ (n₁ (ψ z))
      exact ⟨((κ, κ'), j, j'), ⟨hκ, hκ'⟩, hj, hj'⟩)
    (fun i κ _ r z => (b κ.2.1 κ.2.2 _ r z)⁻¹ * gw w₁ r z κ.2.1 κ.1.1 ^ k * (gw w₂ r z (i.2 0) κ.1.1 ^ k)⁻¹ *
      (gw w₁' (r ≫ ψ) z κ.2.2 κ.1.2)⁻¹ * gw w₂' (r ≫ ψ) z (i.1 PUnit.unit) κ.1.2)
    (fun i κ => by
      refine Rep.mul (Rep.mul (Rep.mul (Rep.mul (Rep.inv ((hb _ _).mono fun z hz => ?_))
        (Rep.zpow (Rep.iso _ _ _ fun z hz => ?_) k)) (Rep.inv (Rep.zpow (Rep.iso _ _ _ fun z hz => ?_) k)))
        (Rep.inv (Rep.iso_pull _ _ _ _ fun z hz => ?_))) (Rep.iso_pull _ _ _ _ fun z hz => ?_)
      exacts [hz.2.2, ⟨hz.2.2.1, hz.2.1.1⟩, ⟨(mQ i _ hz.1).2, hz.2.1.1⟩, ⟨hz.2.2.2, hz.2.1.2⟩,
        ⟨pψ z _ (mQ i _ hz.1).1, hz.2.1.2⟩])
    (fun z i i' κ κ' hi hi' hκ hκ' => by
      have e₀ := gm_div_g (L := G'.PP.L) (L' := P) (F := F) m₂.φ z _ _ i.2 i'.2 (mQ i _ hi).1 (mQ i' _ hi').1
        hi.2 hi'.2
      have e₀' := gm_linComb G.PP.L (fun _ : Fin 1 => 𝟙 _) (fun _ => k) m₂.φ z i.2 i'.2 hi.2 hi'.2
      rw [Fin.prod_univ_one, Category.comp_id] at e₀'
      have e₁ := tb z _ _ _ _ hκ.2.1 hκ.2.2 hκ'.2.1 hκ'.2.2
      have e₂ := h₁ _ (𝟙 _) z _ _ _ _ hκ.2.1 hκ'.2.1 hκ.1.1 hκ'.1.1
      have e₃ := g₂ _ (𝟙 _) z _ _ _ _ (mQ i _ hi).2 (mQ i' _ hi').2 hκ.1.1 hκ'.1.1
      have e₄ := h₁' _ (𝟙 _ ≫ ψ) z _ _ _ _ hκ.2.2 hκ'.2.2 hκ.1.2 hκ'.1.2
      have e₅ := g₂' _ (𝟙 _ ≫ ψ) z _ _ _ _ (pψ z _ (mQ i _ hi).1) (pψ z _ (mQ i' _ hi').1) hκ.1.2 hκ'.1.2
      rw [Category.assoc, hψ, Category.id_comp (m₂.φ ≫ _)] at e₅
      rw [Category.id_comp m₂.φ] at e₃
      refine Eq.trans ?_ (congrArg₂ (· * ·) (e₀.trans (congrArg₂ (· * ·) rfl (congrArg (·⁻¹) e₀'))) rfl).symm
      rw [e₁, e₂, e₃, e₄, e₅]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
      module)
    (fun i _ r z => rigVal G' (i.1 PUnit.unit) _ r z * (rigVal G (i.2 0) _ r z ^ k)⁻¹)
    (fun i => by
      refine Rep.mul (rep_rigVal _ _ fun z hz => ?_) (Rep.inv (Rep.zpow (rep_rigVal _ _ fun z hz => ?_) k))
      exacts [(congrArg (fun q => q z ∈ G'.PP.L.U _) eF).mp (mQ i _ hz).1, (mQ i _ hz).2])
    (fun z i hi => by
      obtain ⟨κ, hκ⟩ := exists_chart t.PP.isLB (eK z)
      obtain ⟨κ', hκ'⟩ := exists_chart t'.PP.isLB (ψ (eK z))
      obtain ⟨j, j', hj, hj', e⟩ := rb z κ κ' hκ hκ'
      refine ⟨((κ, κ'), j, j'), ⟨⟨hκ, hκ'⟩, hj, hj'⟩, ?_⟩
      have r₂ := rigVal_eq h₂ eK heK z _ κ (mQ i _ hi).2 hκ
      have r₄ := rigVal_eq h₂' _ eψ z (i.1 PUnit.unit) κ' (pψ _ _ (mQ i _ hi).1) hκ'
      dsimp only
      rw [e, r₂, r₄]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
      module)
  have le : F ⁻¹ᵁ G'.PP.L.U ν' ⊓ G.PP.L.U ν ≤ Q.U (fun _ => ν', fun _ => ν) := fun z hz =>
    ⟨mem_pull.2 hz.1, Set.mem_iInter.2 fun _ => hz.2⟩
  refine ⟨res le (B _), fun z j j' κ κ' hz hj hj' hκ hκ' => (gm_res _ z le hz _).trans ?_⟩
  have := hB _ (𝟙 _) z (fun _ => ν', fun _ => ν) ((κ, κ'), j, j') (le hz) ⟨⟨hκ, hκ'⟩, hj, hj'⟩
  rwa [Category.id_comp m₂.φ] at this
end GlobalTheory.HkIntegral.PullScalar
