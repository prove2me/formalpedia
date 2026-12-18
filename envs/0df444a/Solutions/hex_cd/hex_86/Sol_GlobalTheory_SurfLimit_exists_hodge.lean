-- Prove2me | solution 1 for GlobalTheory.SurfLimit.exists_hodge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:11:20.516086+00:00
-- url     : https://prove2.me/submissions/ec8d68cb-cd3f-4e51-8c9e-72948e4bd8bc

import Mathlib
import Definitions.hex_66.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalFlagBundleExistsStatement
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_a8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUnique
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Definitions.hex_c2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverDegreeOmega
import Definitions.hex_36.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCh2Deg
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHodgeCh2Omega
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_ee.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagValueSecondChernDegreeStatement
import Definitions.hex_71.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexDegreeEqDeterminantStatement
import Definitions.hex_1a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionLimitStatement
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineFamilyConvergenceStatement
import Definitions.hex_70.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalBaseCharZeroSectionsStatement
import Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricPullbackPolarizedStatement
import Definitions.hex_0e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricFamilyLimitStatement
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_e5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanValueLimitDegree
import Theorems.hex_dc.hex_2e.Thm_GlobalTheory_SurfLimit_isCInf_of_isRegSurf
import Theorems.hex_1d.hex_58.Thm_GlobalTheory_SurfLimit_isCh2Deg_of_isIsometry
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_3d.hex_e4.Thm_GlobalTheory_DetExtendZero_IsExtValue_map
import Theorems.hex_e5.hex_14.Thm_GlobalTheory_DetLine_FromGeneric_IsVal_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_2b.hex_6e.Thm_GlobalTheory_FlagZ_charZero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_f0.hex_0e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateUniformizationInput_ArcInput_charZero
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_98.hex_7d.Thm_GlobalTheory_IsometryPullback_isCh2Deg_of_isIsometry
import Theorems.hex_51.hex_56.Thm_GlobalTheory_IsometryPullback_isIsometry_symm
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_06.hex_52.Thm_GlobalTheory_LocM_Diag_isLocallyNoetherian
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_30.hex_c6.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_semi
import Theorems.hex_55.hex_8c.Thm_GlobalTheory_PPAS_isCInfNorm_of_isHodge
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fb.hex_cb.Thm_GlobalTheory_ShFam_Descent_Rep_map
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_ShFam_Descent_Val_map
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_66.hex_4e.Thm_GlobalTheory_T_hodge_metric_pullback_polarized
import Theorems.hex_28.hex_d0.Thm_GlobalTheory_T_normal_base_char_zero_sections
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_b3.hex_7b.Thm_GlobalTheory_TrueGeo_HorizPt_charZero
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_VMetric_isIsometry_iff
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_cxDeg_congr
import Theorems.hex_3f.hex_91.Thm_GlobalTheory_isDomain_and_isIntegrallyClosed_of_isRegularLocalRing
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_69.hex_6e.Thm_ReciprocityTheory_PGsh_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SurfLimit
namespace GlobalTheory.SurfLimit
theorem _root_.solution (HP : Hypotheses2) (HH : HypothesesH) {r : ℝ} (hr : Ch2Const r) {D : D7} {A : Amb D}
    {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s) {T : Scheme.{0}} [IsIntegral T] (b : T ⟶ s.T.Z.X)
    {q : T ⟶ Sp (𝓞 κ.c.F)} (w : b ≫ s.T.Z.s = q) (hT : IsRegSurf q) (hab : ∀ y : T, b y ∈ abLocus s.T.Z.t.G) :
    ∃ (n : ℕ) (h₀ : VMetric q ((Scheme.Modules.pullback b).obj (LieVB.omega s.T.Z.t.G)) n),
      IsDualEigOn (fun σ' => x.hodge σ') b h₀ ∧
      h₀.IsCh2Deg (r / 2 * cxDeg q ((Scheme.Modules.pullback b).obj (LieVB.omega s.T.Z.t.G)) n) ∧ h₀.IsCInf := by
  have hA := hT.toIsArithVar
  have := hA.isLocallyNoetherian
  obtain ⟨Q, θ, hθ, hL⟩ := GlobalTheory.T.normal_base_char_zero_sections _ _ _ _ _ _ s.T.Z T (fun y => have := hT.regular y
    isDomain_and_isIntegrallyClosed_of_isRegularLocalRing _) hA.charZero b hab
  obtain ⟨g, G, hg⟩ : ∃ g : VMetric q (LieVB.omega Q.A) Q.g, (PPAS.ofPolAV Q).IsHodge g ∧
    g.IsCh2Deg (r / 2 * cxDeg q (LieVB.omega Q.A) Q.g) := hr _ T q hA (PPAS.ofPolAV Q)
  have : QuasiSeparated s.T.Z.t.G.hom := have := s.T.Z.t.semi.separated; inferInstance
  obtain ⟨α, hα⟩ : ∃ α : (Scheme.Modules.pullback b).obj (LieVB.omega s.T.Z.t.G) ≅ LieVB.omega Q.A,
    α.hom = LieVB.omegaBase hθ := ⟨asIso (LieVB.omegaBase hθ), rfl⟩
  have I : (VMetric.map g α.symm).IsIsometry g α :=
    IsometryPullback.isIsometry_symm (φ := α.symm) ((VMetric.isIsometry_iff _).2 rfl)
  have s₀ : g.IsCInf := isCInf_of_isRegSurf hT (PPAS.isCInfNorm_of_isHodge (PPAS.ofPolAV Q) G)
  refine ⟨Q.g, g.map α.symm, GlobalTheory.T.hodge_metric_pullback_polarized HP HH D A N j S κ s x T b q w Q θ hθ hL g G α hα _ I, ?_, s₀.map _⟩
  rw [cxDeg_congr α]
  exact isCh2Deg_of_isIsometry I hg
end GlobalTheory.SurfLimit
