-- Prove2me | solution 1 for GlobalTheory.HodgeSeqSheaf.exists_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:02:53.550838+00:00
-- url     : https://prove2.me/submissions/909198b5-89be-49a9-8fb4-2d5506126a7e

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheaf
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIff
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_53.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjectiveStatement
import Definitions.hex_07.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonOfFibres
import Definitions.hex_aa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianShortExact
import Definitions.hex_58.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeShortExact
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_ChartCmp_JEq_refl
import Theorems.hex_f4.hex_b4.Thm_GlobalTheory_DeRhamSheaf_VB_isVB_of_isDeRhamSheaf
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_HodgeSeqSheaf_isDeRhamSheaf_iff
import Theorems.hex_d1.hex_e0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroSectionBase_isVB_hodge
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_3d.hex_3e.Thm_GlobalTheory_PrincipalPolPairing_exists_iso_dual
import Theorems.hex_e5.hex_21.Thm_GlobalTheory_SameForm_refl
import Theorems.hex_17.hex_d5.Thm_GlobalTheory_T_hodge_into_de_rham_injective
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_VB_lagrangian_shortExact
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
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
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeSeqSheaf
namespace GlobalTheory.HodgeSeqSheaf
theorem _root_.solution (hP : GlobalTheory.CovTop.Hypotheses2) (T : Scheme.{0}) (A : Over T) [GrpObj A] (g : ℕ)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom)
    (hc : ∃ c, GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.IsPrincipalPol A c)
    (H : T.Modules) (hH : GlobalTheory.DeRhamSheaf.IsDeRhamSheaf A H) :
    ∃ S : ShortComplex T.Modules, S.ShortExact ∧ Nonempty (S.X₂ ≅ H) ∧
      Nonempty (S.X₁ ≅ GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.hodge A) ∧
        Nonempty (S.X₃ ≅ GlobalTheory.VB.dual (GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.hodge A)) := by
  obtain ⟨e, he⟩ := (GlobalTheory.HodgeSeqSheaf.isDeRhamSheaf_iff A H).1 hH
  obtain ⟨i, hi⟩ := GlobalTheory.T.hodge_into_de_rham_injective hP T A g hA hg H e he
  obtain ⟨β, hβ, w⟩ := GlobalTheory.PrincipalPolPairing.exists_iso_dual hP.p5 T A g hA hg hc H e he _ i
    fun V hV x => by
      rw [← (hi V hV).2.1]
      exact LinearMap.mem_range_self _ x
  have hV := GlobalTheory.DeRhamSheaf.VB.isVB_of_isDeRhamSheaf hP.p5 T A g hA hg H hH
  haveI := hg
  have hF := GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.isVB_hodge A hA g
  exact ⟨ShortComplex.mk i (β ≫ GlobalTheory.VB.dualMap i) w,
    GlobalTheory.VB.lagrangian_shortExact T g _ H hF hV i β hβ (fun V hV => ⟨(hi V hV).1, (hi V hV).2.2⟩) w,
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
end GlobalTheory.HodgeSeqSheaf
