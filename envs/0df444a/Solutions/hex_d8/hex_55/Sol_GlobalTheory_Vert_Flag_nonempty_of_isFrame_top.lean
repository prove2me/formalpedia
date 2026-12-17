-- Prove2me | solution 1 for GlobalTheory.Vert.Flag.nonempty_of_isFrame_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:10:23.047827+00:00
-- url     : https://prove2.me/submissions/d5a83a37-00ac-44f5-9b2c-697a3319ca3e

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_1a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagExtensionOfSubbundle
import Definitions.hex_1a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOverFieldHasFlag
import Theorems.hex_3f.hex_c3.Thm_GlobalTheory_Vert_Flag_isFrame_biprod_top
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_bb.hex_b0.Thm_GlobalTheory_HolPeriods_Uniformises_comp_equiv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d9.hex_63.Thm_GlobalTheory_IsQuasiRegularSeq_comp_equiv
import Theorems.hex_21.hex_4c.Thm_GlobalTheory_PointUnif_IsExp_comp_equiv
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_dc.hex_47.Thm_GlobalTheory_VB_IsFrame_comp_equiv
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_VB_isFrame_freeFrame
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_VB_isFrame_one
import Theorems.hex_e5.hex_28.Thm_GlobalTheory_VB_isSubbundle_inl
import Theorems.hex_c0.hex_9e.Thm_GlobalTheory_VB_isVB_freeModule_fin
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule
import Theorems.hex_fc.hex_35.Thm_GlobalTheory_Vert_Flag_nonempty_extend
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_65.hex_2c.Thm_GlobalTheory_Weight_StrictPos_ofIso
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
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB
open CategoryTheory.Limits
set_option autoImplicit false
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (app_resM)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Flag
namespace GlobalTheory.Vert.Flag
theorem _root_.solution {X : Scheme.{0}} : ∀ (n : ℕ) (F : X.Modules) (e : Fin n → Γ(F, ⊤)),
    IsFrame e → Nonempty (Vert.Flag F n) := by
  intro n
  induction n with
  | zero =>
    intro F e he
    have h := he.isVB
    rw [Fintype.card_fin] at h
    exact ⟨ofRankZero h⟩
  | succ n ih =>
    intro F e he
    obtain ⟨fl⟩ := ih (freeModule X (Fin n)) (freeFrame X (Fin n)) (isFrame_freeFrame X (Fin n))
    have hA : IsVB (freeModule X (Fin n) ⊞ structureModule X) (n + 1) :=
      (isVB_freeModule_fin X n).biprod (isVB_structureModule X)
    obtain ⟨flA⟩ := nonempty_extend X _ _ biprod.inl n
      (isSubbundle_inl (isVB_structureModule X)) hA fl
    have hf : IsFrame (Sum.elim
        (fun i => (biprod.inl : freeModule X (Fin n) ⟶ _ ⊞ structureModule X).app ⊤
          (freeFrame X (Fin n) i))
        fun i : Fin 1 => (biprod.inr : structureModule X ⟶ freeModule X (Fin n) ⊞ _).app ⊤
          ((fun _ : Fin 1 => (1 : Γ(X, ⊤))) i)) :=
      isFrame_biprod_top (isFrame_freeFrame X (Fin n)) (isFrame_one ⊤)
    exact ⟨flA.ofIso (hf.iso (he.comp_equiv finSumFinEquiv))⟩
end GlobalTheory.Vert.Flag
