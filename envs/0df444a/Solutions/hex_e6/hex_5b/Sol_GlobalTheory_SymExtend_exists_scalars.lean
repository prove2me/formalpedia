-- Prove2me | solution 1 for GlobalTheory.SymExtend.exists_scalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:41:08.251502+00:00
-- url     : https://prove2.me/submissions/9404f8fa-436c-41b4-9144-5d290e688a94

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_7d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfGenericNormalLocalBase
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7b.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdScalB
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfAssociated
import Theorems.hex_9a.hex_5f.Thm_GlobalTheory_SymExtend_gs_trans
import Theorems.hex_e9.hex_ca.Thm_GlobalTheory_SymExtend_cl_eq
import Theorems.hex_7a.hex_dd.Thm_GlobalTheory_SymExtend_exists_mul_of_dvd
import Theorems.hex_7c.hex_16.Thm_P2M_GlobalTheory_SymExtend_gs_scal__161c78c5c1d1
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_03.hex_76.Thm_GlobalTheory_AddFib_exists_chart
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_63.hex_80.Thm_GlobalTheory_CechPicMul_cl_eq
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_66.hex_e7.Thm_GlobalTheory_ExpInt_generic_app_injective
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_cc.hex_76.Thm_GlobalTheory_SecGlue_Rel_gs_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_32.hex_2f.Thm_GlobalTheory_TwistLoc_gc_mul
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.SymExtend
open GlobalTheory.CechPic TopologicalSpace
variable {R : Type} [CommRing R] [IsDomain R] (G : Over (Sp R))
namespace GlobalTheory.SymExtend
theorem _root_.solution [Flat G.hom] [IsIntegral (pullback G.hom (jK R))]
    (hK : Function.Surjective (pullback.snd G.hom (jK R)).appTop.hom) {N : LB G.left} (hN : N.IsLB) (s t : N.Sec)
    (ht : ∀ y, cl t (pullback.fst G.hom (jK R)) y ≠ 0)
    (hst : ∀ y, cl s (pullback.fst G.hom (jK R)) y = cl t (pullback.fst G.hom (jK R)) y) :
    ∃ r r' : R, r ≠ 0 ∧ r' ≠ 0 ∧ ∀ x : G.left, Associates.mk (GlobalTheory.TwistLoc.gc G.hom x r') * cl s (𝟙 _) x =
      Associates.mk (GlobalTheory.TwistLoc.gc G.hom x r) * cl t (𝟙 _) x := by
  have hpb := pullback.condition (f := G.hom) (g := jK R)
  have hinj := GlobalTheory.ExpInt.generic_app_injective G
  generalize pullback.snd G.hom (jK R) = q at hK hpb
  generalize pullback.fst G.hom (jK R) = j at ht hst hpb hinj
  generalize pullback G.hom (jK R) = Y at *
  have pl : ∀ (U : G.left.Opens) (f : Γ(G.left, U)) (y : Y), j y ∈ U →
      gs (𝟙 Y) y (j ⁻¹ᵁ U) ((j.app U).hom f) = gs j y U f := fun U f y hy =>
    (gs_pull (𝟙 Y) j y U hy f).trans (by rw [Category.id_comp])
  have ht' : ∀ a y, j y ∈ N.U a → gs j y (N.U a) (t.f a) ≠ 0 := fun a y hy e =>
    ht y (by rw [cl_eq t j y hy, e]; rfl)
  have loc : ∀ a, ∃ w : Γ(Y, j ⁻¹ᵁ N.U a), ∀ y, j y ∈ N.U a →
      gs j y (N.U a) (s.f a) = gs (𝟙 Y) y (j ⁻¹ᵁ N.U a) w * gs j y (N.U a) (t.f a) := by
    intro a
    obtain ⟨w, hw⟩ := exists_mul_of_dvd (j ⁻¹ᵁ N.U a) ((j.app _).hom (s.f a)) ((j.app _).hom (t.f a))
      (fun y hy => by rw [pl _ _ y hy]; exact ht' a y hy) (fun y hy => by
        rw [pl _ _ y hy, pl _ _ y hy]
        exact (Associates.mk_eq_mk_iff_associated.1
          ((cl_eq s j y hy).symm.trans ((hst y).trans (cl_eq t j y hy)))).symm.dvd)
    refine ⟨w, fun y hy => ?_⟩
    rw [← pl _ _ y hy, ← pl _ _ y hy, hw, gs_mul (𝟙 Y) y (j ⁻¹ᵁ N.U a) hy]
  choose w hw using loc
  obtain ⟨u, hu, -⟩ := Y.sheaf.existsUnique_gluing' (fun a => j ⁻¹ᵁ N.U a) ⊤ (fun a => homOfLE le_top)
    (fun y _ => Opens.mem_iSup.2 (exists_chart hN (j y))) w
    (fun a b => fn_ext (V := j ⁻¹ᵁ N.U a ⊓ j ⁻¹ᵁ N.U b) fun y hy => by
      refine (gs_res (𝟙 Y) y inf_le_left hy _).trans (Eq.trans ?_ (gs_res (𝟙 Y) y inf_le_right hy _).symm)
      refine mul_right_cancel₀ (ht' a y hy.1) ((hw a y hy.1).symm.trans ?_)
      rw [gs_trans s j y hy.1 hy.2, gs_trans t j y hy.1 hy.2, hw b y hy.2, mul_left_comm])
  have hu' : ∀ a y, j y ∈ N.U a → gs j y (N.U a) (s.f a) = gs (𝟙 Y) y ⊤ u * gs j y (N.U a) (t.f a) :=
    fun a y hy => (hw a y hy).trans (congrArg (· * _) ((congrArg (gs (𝟙 Y) y _) (hu a)).symm.trans
      (gs_res (𝟙 Y) y (le_top : j ⁻¹ᵁ N.U a ≤ ⊤) hy u)))
  obtain ⟨k, hk⟩ := hK u
  obtain ⟨⟨r, r', hr'⟩, hκ⟩ := IsLocalization.surj (nonZeroDivisors R)
    ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).hom.hom k)
  have hc : ∀ (y : Y) (a : R), gs j y ⊤ (scal G.hom a) =
      GlobalTheory.TwistLoc.gc (𝟙 Y ≫ q) y (algebraMap R (FractionRing R) a) := fun y a => by
    rw [gs_scal', hpb, Category.id_comp, GlobalTheory.TwistLoc.gc, GlobalTheory.TwistLoc.gc, ← gs_pull q (jK R) y ⊤ trivial]
    exact congrArg (gs q y ⊤) (congrArg (fun f => f.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (FractionRing R))))).symm
  have hrel : ∀ y : Y, gs (𝟙 Y) y ⊤ u * gs j y ⊤ (scal G.hom r') = gs j y ⊤ (scal G.hom r) := fun y => by
    rw [hc, hc, ← hκ, GlobalTheory.TwistLoc.gc_mul, ← gs_scal' q (𝟙 Y) y ((Scheme.ΓSpecIso _).hom.hom k), ← hk]
    congr 2
    rw [scal, Iso.hom_inv_id_apply]
  have key : ∀ a, (G.left.presheaf.map (homOfLE (le_top : N.U a ≤ ⊤)).op).hom (scal G.hom r') * s.f a =
      (G.left.presheaf.map (homOfLE (le_top : N.U a ≤ ⊤)).op).hom (scal G.hom r) * t.f a := fun a =>
    hinj (N.U a) (fn_ext fun y hy => by
      rw [pl _ _ y hy, pl _ _ y hy, gs_mul j y _ hy, gs_mul j y _ hy, gs_res j y _ hy, gs_res j y _ hy, hu' a y hy,
        ← hrel]
      ring)
  refine ⟨r, r', ?_, nonZeroDivisors.ne_zero hr', fun x => ?_⟩
  · rintro rfl
    have hk0 : k = 0 := by
      have h0 : (Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).hom.hom k = 0 := by
        rw [map_zero] at hκ
        exact (mul_eq_zero.1 hκ).resolve_right ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2
          (nonZeroDivisors.ne_zero hr'))
      rw [← Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))) k]
      exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).inv.hom h0).trans (map_zero _)
    obtain ⟨y⟩ : Nonempty Y := inferInstance
    obtain ⟨a, ha⟩ := exists_chart hN (j y)
    apply ht y
    rw [← hst, cl_eq s j y ha, hu' a y ha, ← hk, hk0, map_zero, gs_eq (𝟙 Y) y ⊤ trivial, map_zero, map_zero,
      MulZeroClass.zero_mul]
    rfl
  · obtain ⟨a, ha⟩ := exists_chart hN x
    have := congrArg (gs (𝟙 G.left) x (N.U a)) (key a)
    rw [gs_mul _ x _ ha, gs_mul _ x _ ha, gs_res _ x _ ha, gs_res _ x _ ha, gs_scal', gs_scal',
      Category.id_comp] at this
    rw [cl_eq s (𝟙 _) x ha, cl_eq t (𝟙 _) x ha, Associates.mk_mul_mk, Associates.mk_mul_mk, this]
end GlobalTheory.SymExtend
