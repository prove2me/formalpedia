-- Prove2me | solution 1 for GlobalTheory.VMetric.FlagModel.mul_deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:47:00.526713+00:00
-- url     : https://prove2.me/submissions/d575e4d5-fee4-480e-a8bc-de148130cb12

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_40.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroResidueFieldGenericPoint
import Definitions.hex_35.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagCh2Indep
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExceptional
import Definitions.hex_1a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyFlagModel
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsometryPullIdComp
import Definitions.hex_d4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFlagCh2
import Definitions.hex_c5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDegEq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_29.hex_84.Thm_GlobalTheory_ArcPointDescent_exists_common
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_CommonModel_exists_common
import Theorems.hex_43.hex_58.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_comp
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_bc.hex_48.Thm_GlobalTheory_FlagChain_exists_common
import Theorems.hex_7e.hex_43.Thm_GlobalTheory_FlagPull_isFlagCh2_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_77.hex_5c.Thm_GlobalTheory_InvExt_exists_common
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Recombine_exists_common
import Theorems.hex_da.hex_11.Thm_GlobalTheory_RegCover_exists_common
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_82.hex_2c.Thm_GlobalTheory_VMetric_isFlagCh2_ofIso
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_VMetric_isIsometry_iff
import Theorems.hex_15.hex_d7.Thm_GlobalTheory_VMetric_isIsometry_pull_id_comp
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fe.hex_df.Thm_GlobalTheory_ZM_UnivProp_exists_common
import Theorems.hex_6a.hex_99.Thm_GlobalTheory_isFlagCh2_indep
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.VMetric
namespace GlobalTheory.VMetric
namespace FlagModel
theorem _root_.solution (hA : GlobalTheory.Published.ArCalc) {k : Type} [CommRing k] {X : Scheme.{0}}
    {p : X ⟶ Sp k} [IsIntegral X]
    (hreg : ∀ (Y : Scheme.{0}) (q : Y ⟶ Sp k) [IsIntegral Y], IsArithVar q 1 → Nonempty (RegCover q))
    (hX : IsArithVar p 1) {E : X.Modules} {r : ℕ} {h : VMetric p E r} (M₁ M₂ : h.FlagModel)
    {a₁ a₂ : ℝ} (h₁ : IsFlagCh2 M₁.cInf M₁.flag a₁) (h₂ : IsFlagCh2 M₂.cInf M₂.flag a₂) :
    a₁ * M₂.deg = a₂ * M₁.deg := by
  obtain ⟨Z, _, t₁, t₂, w, hZ, g₁, g₂, r₁, r₂⟩ :=
    RegCover.exists_common hX M₁.toRegCover M₂.toRegCover
  have e₁ : t₁ ≫ M₁.ρ ≫ p = (t₁ ≫ M₁.ρ) ≫ p := (Category.assoc _ _ _).symm
  have e₂ : t₂ ≫ M₂.ρ ≫ p = (t₁ ≫ M₁.ρ) ≫ p := by rw [w, Category.assoc]
  obtain ⟨f₁, F₁⟩ := GlobalTheory.FlagPull.isFlagCh2_pull hA k _ _ Z _ M₁.reg.toIsArithVar hZ t₁ e₁ g₁ r₁
    _ _ _ M₁.cInf M₁.flag
  obtain ⟨f₂, F₂⟩ := GlobalTheory.FlagPull.isFlagCh2_pull hA k _ _ Z _ M₂.reg.toIsArithVar hZ t₂ e₂ g₂ r₂
    _ _ _ M₂.cInf M₂.flag
  have key : ∀ (Y : Scheme.{0}) (ρ : Y ⟶ X) (t : Z ⟶ Y) (u : Z ⟶ X) (q : Z ⟶ Sp k) (_ : t ≫ ρ = u)
      (hu : u ≫ p = q) (e : t ≫ ρ ≫ p = q) (H : ((h.pull ρ rfl).pull t e).IsCInf)
      (f : Vert.Flag ((Scheme.Modules.pullback t).obj ((Scheme.Modules.pullback ρ).obj E)) r) (a : ℝ),
      IsFlagCh2 H f a → ∃ (H' : (h.pull u hu).IsCInf)
        (f' : Vert.Flag ((Scheme.Modules.pullback u).obj E) r), IsFlagCh2 H' f' a := by
    rintro Y ρ t _ q rfl hu e H f a ha
    have I := (GlobalTheory.VMetric.isIsometry_pull_id_comp k X p E r h).2 Y Z _ q ρ t rfl e hu
    have H' : (h.pull (t ≫ ρ) hu).IsCInf := by
      rw [(VMetric.isIsometry_iff _).1 I]
      exact H.map _
    exact ⟨H', _, (GlobalTheory.VMetric.isFlagCh2_ofIso k Z q _ _ r _ _ _ H H' f a I).1 ha⟩
  obtain ⟨H₁, f₁', A₁⟩ := key _ M₁.ρ t₁ _ _ rfl rfl e₁ _ f₁ _ ((F₁ a₁).1 h₁)
  obtain ⟨H₂, f₂', A₂⟩ := key _ M₂.ρ t₂ _ _ w.symm rfl e₂ _ f₂ _ ((F₂ a₂).1 h₂)
  have A := GlobalTheory.isFlagCh2_indep hA k Z _ hreg hZ _ r _ H₁ f₁' f₂' _ _ A₁ A₂
  have d : M₁.deg * t₁.residueDegree (genericPoint Z) =
      M₂.deg * t₂.residueDegree (genericPoint Z) := by
    have c₁ := CurveDegreesCompare.residueDegree_comp t₁ M₁.ρ (genericPoint Z)
    have c₂ := CurveDegreesCompare.residueDegree_comp t₂ M₂.ρ (genericPoint Z)
    rw [g₁] at c₁
    rw [g₂, ← w, c₁] at c₂
    exact c₂
  have d' : (M₁.deg : ℝ) * t₁.residueDegree (genericPoint Z) =
      M₂.deg * t₂.residueDegree (genericPoint Z) := by exact_mod_cast d
  have n₂ : (t₂.residueDegree (genericPoint Z) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₂
  refine mul_left_cancel₀ n₂ ?_
  linear_combination (M₁.deg : ℝ) * A - a₁ * d'
end FlagModel
end GlobalTheory.VMetric
