-- Prove2me | solution 1 for GlobalTheory.AbDatum.exists_isDRAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:12:05.857966+00:00
-- url     : https://prove2.me/submissions/3618aed2-450b-4413-833a-6a6f070f9fc8

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_52.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasicoherentHomFromAffine
import Definitions.hex_fe.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeRhamRingAction
import Theorems.hex_12.hex_ce.Thm_GlobalTheory_AbDatum_DRAct_actPull_one
import Theorems.hex_b6.hex_a9.Thm_GlobalTheory_AbDatum_DRAct_actPull_mul
import Theorems.hex_bb.hex_64.Thm_GlobalTheory_AbDatum_DRAct_actPull_add
import Theorems.hex_c8.hex_91.Thm_GlobalTheory_AbDatum_DRAct_exists_hom
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2f.hex_65.Thm_GlobalTheory_AbDatum_hom_ext_affine
import Theorems.hex_3b.hex_27.Thm_GlobalTheory_AlgGroupAdic_exists_hom
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_92.hex_1f.Thm_GlobalTheory_CharTransport_exists_hom
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_32.hex_01.Thm_GlobalTheory_InfAdeleCM_exists_hom
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_KernelYoneda_exists_hom
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_Reg_LiftUnique_exists_hom
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_c0.hex_84.Thm_GlobalTheory_SecRingIso_hom_ext_affine
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_de.hex_2c.Thm_GlobalTheory_TripleExt_exists_hom
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_ZH_GradedCharts_exists_hom
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
import Theorems.hex_41.hex_2a.Thm_GlobalTheory_ZM_SegreCoord_hom_ext_affine
import Theorems.hex_70.hex_8b.Thm_GlobalTheory_ZM_UnivProp_hom_ext_affine
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.AbDatum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbDatum.DRAct
namespace GlobalTheory.AbDatum
theorem _root_.solution : ∀ (O : Type) [CommRing O] (T : Scheme.{0}) (A : Over T) [GrpObj A],
    IsAbelianScheme A → ∀ (i : OAct O A) (H : T.Modules)
    (e : ∀ (V : T.Opens) (hV : IsAffineOpen V), Γ(H, V) ≃ₗ[Γ(T, V)] primDR (onAff A hV)), IsDRIso A H e →
    ∃ ρ : O →+* End H, IsDRAct e i ρ := by
  intro O _ T A _ _ i H e he
  choose u hu using exists_hom i e he
  have h1 : u 1 = 𝟙 H := hom_ext_affine fun V hV s ↦
    (e V hV).injective ((hu 1 V hV s).trans (actPull_one i hV (e V hV s)))
  have h2 (x y : O) : u (x * y) = u y ≫ u x := hom_ext_affine fun V hV s ↦ by
    change (u (x * y)).app V s = (u x).app V ((u y).app V s)
    apply (e V hV).injective
    rw [hu, hu, hu, actPull_mul]
  have h3 (x y : O) : u (x + y) = u x + u y := hom_ext_affine fun V hV s ↦ by
    change (u (x + y)).app V s = (u x).app V s + (u y).app V s
    apply (e V hV).injective
    rw [map_add, hu, hu, hu, actPull_add]
  exact ⟨RingHom.mk' { toFun x := (u x : End H), map_one' := h1, map_mul' := h2 } h3, hu⟩
end GlobalTheory.AbDatum
