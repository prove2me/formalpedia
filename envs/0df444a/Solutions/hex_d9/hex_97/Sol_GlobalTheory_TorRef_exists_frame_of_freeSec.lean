-- Prove2me | solution 1 for GlobalTheory.TorRef.exists_frame_of_freeSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:43:01.283045+00:00
-- url     : https://prove2.me/submissions/c247ed55-35bd-4d9e-a2a3-b76915e5f861

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointExtendsPowerSeries
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecMapFromSpecOfRangeSubset
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_07.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PulledSectionsFormBasisIdOfPulledSectionsFormBas
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Theorems.hex_82.hex_07.Thm_GlobalTheory_TorRef_exists_trait_map
import Theorems.hex_29.hex_f7.Thm_GlobalTheory_TorRef_exists_rw
import Theorems.hex_59.hex_8c.Thm_GlobalTheory_TorRef_exists_thr_iso
import Theorems.hex_78.hex_50.Thm_GlobalTheory_TorRef_exists_iso_cmp
import Theorems.hex_69.hex_60.Thm_GlobalTheory_TorRef_basis_thr_iff
import Theorems.hex_4d.hex_13.Thm_GlobalTheory_TorRef_lin_one_of
import Theorems.hex_48.hex_7c.Thm_GlobalTheory_TorRef_value_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_93.hex_3e.Thm_GlobalTheory_FramePull_cmp_comm
import Theorems.hex_af.hex_9a.Thm_GlobalTheory_FramePull_exists_cmp
import Theorems.hex_a3.hex_47.Thm_GlobalTheory_FramePull_exists_isPull
import Theorems.hex_b9.hex_04.Thm_GlobalTheory_FramePull_exists_thr_down
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_c2.hex_62.Thm_GlobalTheory_LN_ArcExtends_spMap_jK
import Theorems.hex_a2.hex_16.Thm_GlobalTheory_LN_PreCompare_exists_cmp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_3e.hex_a8.Thm_GlobalTheory_MorAlg_exists_isPull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_80.hex_a6.Thm_GlobalTheory_ThetaBaseChange_exists_cmp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_15.hex_05.Thm_GlobalTheory_UT_PrimPull_exists_cmp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam
open scoped CategoryTheory.Obj Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open GlobalTheory.FramePull GlobalTheory.ConstFam
namespace GlobalTheory.TorRef
theorem _root_.solution (hG : GlobalFnsSt) {R : Type} [CommRing R]
    [IsDomain R] {Z : Scheme.{0}} (t : SAB H (Sp R)) (tC : SAB H Z) (u : SAB H (Sp (FractionRing R)))
    (x : Sp (FractionRing R) ⟶ Z) (hu : IsProper u.G.hom) (aT : SABMap u t (jK R)) (aC : SABMap u tC x) (N : ℕ)
    (hF : FreeSec t N) : ∃ (n : ℕ) (f : Fin n → LB.Sec (LPow tC.G tC.PP.L (N : ℤ) (Over.mk x))),
      IsFrame tC.G tC.PP.L N x f := by
  obtain ⟨n, b, hb⟩ := hF
  obtain ⟨wT, rT⟩ := exists_rw aT
  obtain ⟨wC, rC⟩ := exists_rw aC
  obtain ⟨ΦR, a₁, a₂⟩ := exists_cmp aT.cart.1 (T := Over.mk (𝟙 (Sp (FractionRing R)))) (T₀ := Over.mk (𝟙 (Sp R))) (jK R)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨Φx, i₀, x₁, x₂⟩ := exists_iso_cmp aC.cart.1 (𝟙 (Sp (FractionRing R))) x (Category.id_comp _)
  choose a hA using fun i => exists_thr_down ((isGen_iff _).2 rT.1) t.PP.isLB u.PP.isLB a₂ (b i)
  choose f hf using fun i => exists_thr_iso ((isGen_iff _).2 rC.1) tC.PP.isLB u.PP.isLB x₂ (a i)
  refine ⟨n, f, fun W _ _ _ hW φ gam hg χ h => ?_⟩
  have hinj : Function.Injective φ := fun p q e => IsFractionRing.injective R (FractionRing R)
    (gam.injective (by rw [hg, hg, e]))
  obtain ⟨Dd, tW, c0, mm, a1, a3, hD, e₁, e₂⟩ := exists_trait_map hu aT aC hW φ gam hg χ h
  obtain ⟨w0, r0⟩ := exists_rw c0
  obtain ⟨wm, rm⟩ := exists_rw mm
  obtain ⟨w1, r1⟩ := exists_rw a1
  obtain ⟨w3, r3⟩ := exists_rw a3
  have g1 := (isGen_iff _).2 r1.1
  have g3 := (isGen_iff _).2 r3.1
  obtain ⟨Φ1, p₁, p₂⟩ := exists_cmp a1.cart.1 (T := Over.mk (𝟙 (Sp W))) (T₀ := Over.mk (𝟙 (Sp R))) (spMap φ)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨Φ1', i₁, q₁, q₂⟩ := exists_iso_cmp a1.cart.1 (𝟙 (Sp W)) (spMap φ) (Category.id_comp _)
  obtain ⟨Φ3, i₃, s₁, s₂⟩ := exists_iso_cmp a3.cart.1 (𝟙 (Sp W)) χ (Category.id_comp _)
  choose c hc using fun i => exists_thr_down g1 t.PP.isLB tW.PP.isLB p₂ (b i)
  choose b' hb' using fun i => exists_thr_iso g3 tC.PP.isLB tW.PP.isLB s₂ (c i)
  have B₁ : BasisAlong tW.G tW.PP.L N (𝟙 _) c :=
    (basis_thr_iff g1 t.PP.isLB tW.PP.isLB (h₀ := toBase φ) (h := 𝟙 _) q₁ q₂
      (cmp_comm p₁ p₂ q₁ q₂ ((Category.id_comp _).trans (Category.id_comp _).symm)) hc).1 (hb W hW φ hinj)
  have B₂ : BasisAlong tC.G tC.PP.L N (𝟙 _) b' :=
    (basis_thr_iff g3 tC.PP.isLB tW.PP.isLB (h₀ := 𝟙 _) (h := 𝟙 _) s₁ s₂
      (by rw [id_whiskerRight, id_whiskerRight, Over.id_left, Over.id_left, Category.comp_id, Category.id_comp]) hb').2 B₁
  refine ⟨b', B₂, fun i => ?_⟩
  obtain ⟨s, hs⟩ := exists_isPull (Over.homMk (jK W) rfl : Over.mk (jK W ≫ χ) ⟶ Over.mk χ) (b' i)
  refine ⟨s, lin_one_of fun Y r z J hJ => (hs Y r z J hJ).trans ?_, lin_one_of hs⟩
  exact (value_eq hG h (ArcExtends.spMap_jK hg) hD e₁ e₂ rT rC r0 rm r1 r3 a₁ a₂ x₁ x₂ p₁ p₂ s₁ s₂ (hA i) (hf i) (hc i)
    (hb' i) r z hJ).symm
end GlobalTheory.TorRef
