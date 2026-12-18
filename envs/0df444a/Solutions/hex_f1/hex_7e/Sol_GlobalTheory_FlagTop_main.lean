-- Prove2me | solution 1 for GlobalTheory.FlagTop.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:56:36.425963+00:00
-- url     : https://prove2.me/submissions/65b8c8a2-c12d-4981-8fb7-b72e1383525f

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundleStatement
import Definitions.hex_b2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleTotalSpaceIrreducibleStatement
import Definitions.hex_a1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectiveOverBaseStatement
import Definitions.hex_0a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimensionStatement
import Definitions.hex_16.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectionSurjective
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundlePullFlag
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimension
import Theorems.hex_88.hex_53.Thm_GlobalTheory_FlagTop_smoothRel
import Theorems.hex_31.hex_45.Thm_GlobalTheory_FlagTop_exists_isTop
import Theorems.hex_14.hex_28.Thm_Formalism_L2_Col_GSD_Iso_dim_eq
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_00.hex_17.Thm_GlobalTheory_FlagSurj_isFlagBundle_surjective
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_5b.hex_aa.Thm_GlobalTheory_PelCoordPull_dim_eq
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PosBaseChange_dim_eq
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_a4.hex_e4.Thm_GlobalTheory_SmoothDimTotal_topologicalKrullDim_eq_of_smooth_surjective
import Theorems.hex_da.hex_7e.Thm_GlobalTheory_T_exists_flag_bundle
import Theorems.hex_ac.hex_fb.Thm_GlobalTheory_T_flag_bundle_projective_over_base
import Theorems.hex_81.hex_08.Thm_GlobalTheory_T_flag_bundle_total_space_irreducible
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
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
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_4f.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_isDomain
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagTop
open TopologicalSpace Limits
namespace GlobalTheory.FlagTop
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (p : X ⟶ Sp k) (d : ℕ), IsArithVar p d → ∀ (E : X.Modules) (r : ℕ), VB.IsVB E r → Nonempty (FlagSp E r) ∧ ∀ F : FlagSp E r, IsArithVar (F.π ≫ p) (d + r.choose 2) ∧ Smooth F.π ∧ ∀ z : X, ∃ y, F.IsTop z y ∧ closure {y} = F.π ⁻¹' closure {z} ∧ ∀ n : ℕ, topologicalKrullDim (closure ({z} : Set X)) = (n : ℕ) → topologicalKrullDim (closure ({y} : Set F.Y)) = (n + r.choose 2 : ℕ) := by
  intro k _ X _ _ p d hp E r hE
  refine ⟨?_, fun F => ?_⟩
  · obtain ⟨Y, π, fl, h⟩ := GlobalTheory.T.exists_flag_bundle X Unit (fun _ => E) (fun _ => r) (fun _ => hE)
    exact ⟨⟨Y, π, fl (), h⟩⟩
  haveI := smoothRel hE F
  haveI : Smooth F.π := SmoothOfRelativeDimension.smooth (r.choose 2) F.π
  refine ⟨?_, this, exists_isTop hE F⟩
  haveI := hp.isNoetherianRing
  haveI := GlobalTheory.T.flag_bundle_total_space_irreducible X F.Y F.π Unit _ _ _ (fun _ => hE) F.univ
  haveI : IsReduced F.Y := GlobalTheory.isReduced_of_smooth_of_isReduced F.π
  refine ⟨hp.isDomain, hp.finite, isIntegral_of_irreducibleSpace_of_isReduced F.Y,
    GlobalTheory.T.flag_bundle_projective_over_base k X F.Y p F.π Unit _ _ _ hp.isProjOver (fun _ => hE) F.univ, ?_, ?_⟩
  · rw [Category.assoc]
    have := hp.flat
    infer_instance
  · exact GlobalTheory.SmoothDimTotal.topologicalKrullDim_eq_of_smooth_surjective X F.Y F.π _ d
      (GlobalTheory.FlagSurj.isFlagBundle_surjective X F.Y F.π Unit _ _ _ (fun _ => hE) F.univ) hp.dim_eq
end GlobalTheory.FlagTop
