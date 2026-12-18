-- Prove2me | solution 1 for GlobalTheory.ArLieBase.exists_lieBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:33:31.411479+00:00
-- url     : https://prove2.me/submissions/64cdaa3e-7b79-4184-bb0b-aefe25215526

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyConnectedComponentGenericFibre
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_42.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointOverGeometricBasePoint
import Definitions.hex_d2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartSectionBound
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_fa.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionSplittingTorsion
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExists
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_c7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionSplittingTorsionStatement
import Definitions.hex_17.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelClosedSubvarietyStatement
import Definitions.hex_23.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFiniteExtensionStatement
import Definitions.hex_0b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelAffineCoverRadicalStatement
import Definitions.hex_d0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusCyclotomicPointStatement
import Definitions.hex_28.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisLatticePresentationStatement
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealPAdicNormStatement
import Definitions.hex_3f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliPointTangentFrameComplexStatement
import Definitions.hex_d0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveModuleRankGenericSpreadStatement
import Definitions.hex_0f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliTangentFrameBaseChangeStatement
import Definitions.hex_0b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagCompactification
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityCriterionNormalModelStatement
import Definitions.hex_3a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFirstStatement
import Definitions.hex_2f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleGluingCocycleStatement
import Definitions.hex_8f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightSecondStatement
import Definitions.hex_eb.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightThirdStatement
import Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFourthStatement
import Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFifthStatement
import Definitions.hex_da.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelSmoothFlagHeightStatement
import Definitions.hex_60.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieBase
import Theorems.hex_d2.hex_8c.Thm_GlobalTheory_ArLieBase_exists_bundle
import Theorems.hex_4a.hex_0f.Thm_GlobalTheory_ArLieBase_exists_base
import Theorems.hex_16.hex_ad.Thm_GlobalTheory_ArLieBase_exists_comp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_de.hex_ab.Thm_GlobalTheory_AbelianLocusNormalisation_exists_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_b9.hex_b4.Thm_GlobalTheory_ArcFlow_exists_comp
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b1.hex_e0.Thm_GlobalTheory_CompModel_exists_comp
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_93.hex_94.Thm_GlobalTheory_DetExtendZero_IsExtValue_change
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_Ex_UnitNorm_exists_base
import Theorems.hex_61.hex_1c.Thm_GlobalTheory_Ex_UnitVal_exists_base
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_fa.hex_fa.Thm_GlobalTheory_Mean4O_Setup_CoreWith_hm_eq
import Theorems.hex_5c.hex_46.Thm_GlobalTheory_Mean4O_Setup_setB_eq
import Theorems.hex_95.hex_f4.Thm_GlobalTheory_Mem_BaseEx_exists_base
import Theorems.hex_bb.hex_13.Thm_GlobalTheory_Mem_BaseExt_exists_base
import Theorems.hex_c8.hex_48.Thm_GlobalTheory_Mem_BaseField_exists_base
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_a1.hex_64.Thm_GlobalTheory_ShFam_ConjMet_eigMetAt_conj
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_hodge_smoothOn
import Theorems.hex_e3.hex_11.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_smoothOn_eigMetAt_some
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_d7.hex_a3.Thm_GlobalTheory_T_arithmetic_model_flag_height_fifth
import Theorems.hex_32.hex_99.Thm_GlobalTheory_T_arithmetic_model_smooth_flag_height
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_93.hex_2d.Thm_GlobalTheory_WtBundle_exists_bundle
import Theorems.hex_ca.hex_5e.Thm_GlobalTheory_ZH_SecCoord_exists_bundle
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1b.hex_23.Thm_GlobalTheory_ZM_CycBase_exists_base
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArLieBase
namespace GlobalTheory.ArLieBase
theorem _root_.solution : ∀ (D : D7) (O : Setup D), O.Core → ∀ B : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ c : O.s.Comp,
    ∃ (Bs : Scheme.{0}) (_ : IsIntegral Bs) (q : Bs ⟶ Sp (𝓞 D.what₂.LL)) (_ : IsArithVar q (dimGr D.what₂.Tau O.N O.j))
      (_ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Bs) (E : D.what₂.Tau × Bool → Bs.Modules)
      (h : ∀ a, VMetric q (E a) (rkB D.what₂.Tau O.N O.j a)) (_ : ∀ a, (h a).IsCInf), LieBase O B R c q E h := by
  intro D O ⟨x, P, hc⟩ B R hR c
  have : IsGalois ℚ D.host.E := D.host.hostE_isGalois
  obtain ⟨V, _, j, hj, hdim, hr⟩ := exists_comp O c
  have hd0 : 2 * (NumberField.discr D.host.E).natAbs ≠ 0 :=
    mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero _))
  obtain ⟨X, W, q, jB, πB, ρ, ⟨hq, hpb, hfin, hrg, -⟩, hn, hloc⟩ := exists_base O.s.T.Z O.κ.e j hj hdim
    (FlagAr.setB O.Y B)
    (fun p hp => by
      rw [O.setB_eq] at hp
      rcases Finset.mem_union.1 hp with h | h
      exacts [(Finset.mem_filter.1 h).2, Nat.prime_of_mem_primeFactors h])
    (fun p hp h => Finset.mem_union_right _ (Finset.mem_union_left _
      (Nat.mem_primeFactors.2 ⟨hp, h.mul_left 2, hd0⟩)))
  have hrk : ∀ a : D.what₂.Tau × Bool, rkB D.what₂.Tau O.N O.j a = O.S.Dw.mult (embB D a) := by
    rintro ⟨τ, _ | _⟩
    · have := O.S.rank_eq
      have := O.S.p_eq
      change O.N - O.j = O.S.Dw.mult (conjEmb (DV.tauEmb D τ))
      rw [GlobalTheory.Harm.mult_conjEmb_of_mem O.S.Dw (Amb.cm O.A τ)]
      omega
    · exact ((GlobalTheory.Harm.mult_of_mem O.S.Dw (Amb.cm O.A τ)).trans O.S.p_eq).symm
  choose E uu hvb hfr hlat using fun a : D.what₂.Tau × Bool =>
    exists_bundle O.s.T.Z O.κ.e hq hn hpb (rkB D.what₂.Tau O.N O.j a) (embB D a) (ArIn.ind (FlagAr.setB O.Y B)) (!a.2)
      (by rw [hrk]; exact hloc _)
  let G : ∀ σ', EigMet O.s.T.Z σ' := fun σ' => x.eigMetAt σ' (some R)
  have hG : EigConj O.s.T.Z G := fun σ σ' y y' g g' τ hσ e hg => GlobalTheory.ShFam.ConjMet.eigMetAt_conj x hσ e hg τ _
  choose h hh using fun a : D.what₂.Tau × Bool =>
    GlobalTheory.T.arithmetic_model_flag_height_fifth _ _ _ _ _ _ _ _ O.s.T.Z _ O.κ.e X W q jB πB hpb (E a) _ _ _ (hrk a) (uu a) G (hvb a) (hfr a) hG
  have hsm := O.s.T.smooth
  refine ⟨X, hq.isIntegral, q, hq, hn, E, h, fun a => GlobalTheory.T.arithmetic_model_smooth_flag_height _ _ _ _ _ _ _ _ O.s.T.Z _ O.κ.e X W q jB πB hpb (E a) _ _ _
    (hrk a) (uu a) G (h a) (hfr a) (fun σ' => ToroidalCompactificationData.smoothOn_eigMetAt_some _ _ _ _ _ _ _ x σ' R hR
      (ToroidalCompactificationData.hodge_smoothOn _ _ _ _ _ _ _ x σ')) (hh a),
    W, jB, πB, hpb, uu, G, hfin, hrg.trans hr, hfr, hlat, fun σ n => ?_, fun a => ⟨hrk a, hh a⟩⟩
  rw [hc.hm_eq]
  rfl
end GlobalTheory.ArLieBase
