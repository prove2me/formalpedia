-- Prove2me | solution 1 for GlobalTheory.ShFam.Cell.exists_cell_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:25:28.239802+00:00
-- url     : https://prove2.me/submissions/1f34df11-d839-4e93-87cf-5c51d4f34d28

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEigenFrameLocalStatement
import Definitions.hex_31.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentEigenFrameCompatStatement
import Definitions.hex_6c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentFramePermutationStatement
import Definitions.hex_43.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenFrameStatement
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenFrameCompStatement
import Definitions.hex_f4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormalStatement
import Definitions.hex_c4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalSmoothLocalModel
import Theorems.hex_27.hex_af.Thm_GlobalTheory_ShFam_Cell_existsUnique_of_coords
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4f.hex_cc.Thm_GlobalTheory_T_affine_space_smooth_normal
import Theorems.hex_a6.hex_41.Thm_GlobalTheory_T_exists_affine_eigen_frame_local
import Theorems.hex_74.hex_ef.Thm_GlobalTheory_T_flag_component_eigen_frame_compat
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_T_flag_component_frame_permutation
import Theorems.hex_5f.hex_8c.Thm_GlobalTheory_T_flag_toroidal_eigen_frame
import Theorems.hex_65.hex_1e.Thm_GlobalTheory_T_flag_toroidal_eigen_frame_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_28.hex_e3.Thm_P2M_GlobalTheory_ShFam_Cell_cellMap___49028cf4805e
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
namespace GlobalTheory.ShFam.Cell
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (y : (Φ.C k).Y.X), ∃ (W : (Φ.C k).Y.X.Opens) (T : Scheme.{0}) (h : W.toScheme ⟶ T) (g : T ⟶ gen s.T.Z), y ∈ W ∧ Smooth g ∧ LocallyOfFiniteType g ∧ IsIntegral T ∧ (∀ t : T, IsIntegrallyClosed (T.presheaf.stalk t)) ∧ h ≫ g = W.ι ≫ (Φ.C k).π ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T), ∃! x : Spec (.of Ω) ⟶ W.toScheme, x ≫ h = t := by
  intro D A N j S κ s Φ k y
  have hsm : Smooth (genStr s.T.Z) := SmoothOfRelativeDimension.smooth S.Dw.dim _
  obtain ⟨V, hV, φV, f₀, hyV, hVi, hstr⟩ := GlobalTheory.T.exists_affine_eigen_frame_local hsm ((Φ.C k).π y)
  obtain ⟨w, hyW⟩ := GlobalTheory.T.flag_component_eigen_frame_compat (Φ.C k) hV f₀ hstr y hyV
  obtain ⟨u, hu⟩ := GlobalTheory.T.flag_component_frame_permutation (Φ.C k) hV f₀ w
  obtain ⟨h1, h2, h3, h4⟩ := GlobalTheory.T.affine_space_smooth_normal (gen s.T.Z) _ (genStr s.T.Z) hsm V hV hVi (Coord S.Dw)
  refine ⟨cellOpen (Φ.C k) hV f₀ w, 𝔸(Coord S.Dw; V.toScheme),
    AffineSpace.homOfVector (cellMap (Φ.C k) hV f₀ w) (coordTop (Φ.C k) hV f₀ w u),
    (𝔸(Coord S.Dw; V.toScheme) ↘ V.toScheme) ≫ V.ι, hyW, h1, h2, h3, h4, ?_, ?_⟩
  · rw [← Category.assoc, AffineSpace.homOfVector_over]
    exact cellMap_ι _ _ _ _
  · intro Ω _ _ t
    refine existsUnique_of_coords _ _ _ _ _ _ (fun x a => ?_) t
    obtain ⟨p, hp, hpa⟩ := GlobalTheory.T.flag_toroidal_eigen_frame_comp Φ k hV f₀ hstr hVi w u hu y hyW Ω x a
    exact ⟨p, ⟨hp, hpa⟩, fun q ⟨hq, hqa⟩ => GlobalTheory.T.flag_toroidal_eigen_frame Φ k hV f₀ w u hu Ω q p (hq.trans hp.symm)
      fun i => (hqa i).trans (hpa i).symm⟩
end GlobalTheory.ShFam.Cell
