-- Prove2me | solution 1 for GlobalTheory.UnipThetaTermX.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T23:55:17.86997+00:00
-- url     : https://prove2.me/submissions/99fdea53-aec6-4b4f-a769-ffcb963c08ba

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
import Definitions.hex_59.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecomposition
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirstStatement
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentNinth
import Theorems.hex_ac.hex_ee.Thm_GlobalTheory_UnipThetaTermX_incV_injective
import Theorems.hex_16.hex_f7.Thm_GlobalTheory_UnipThetaTermX_unip_fix
import Theorems.hex_fb.hex_28.Thm_GlobalTheory_UnipThetaTermX_rat_mat
import Theorems.hex_c1.hex_47.Thm_GlobalTheory_UnipThetaTermX_unitary_of_rat
import Theorems.hex_40.hex_f2.Thm_GlobalTheory_UnipThetaTermX_form_mulVec
import Theorems.hex_b1.hex_7c.Thm_GlobalTheory_UnipThetaTermX_form_add_left
import Theorems.hex_98.hex_18.Thm_GlobalTheory_UnipThetaTermX_form_smul_left
import Theorems.hex_36.hex_f9.Thm_GlobalTheory_UnipThetaTermX_form_herm_swap
import Theorems.hex_29.hex_3b.Thm_GlobalTheory_UnipThetaTermX_span_plane
import Theorems.hex_85.hex_a0.Thm_P2M_GlobalTheory_UnipThetaTermX_mul_vecMulVec__80669e7d96c8
import Theorems.hex_34.hex_54.Thm_GlobalTheory_UnipThetaTermX_incM_mul_one
import Theorems.hex_92.hex_28.Thm_GlobalTheory_UnipThetaTermX_vecMulVec_split
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_AdaptedPlaneBasis_sigma_sigma
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_28.hex_31.Thm_GlobalTheory_HeisSchA_rho_mem_schA
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_e7.hex_67.Thm_GlobalTheory_MixedLagrX_form_add_left
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_MixedLagrX_form_smul_left
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_44.hex_3a.Thm_GlobalTheory_PlaneLevi_form_add_left
import Theorems.hex_6c.hex_a7.Thm_GlobalTheory_PlaneLevi_form_smul_left
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_0b.hex_67.Thm_GlobalTheory_SplitUnitary_form_add_left
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_8c.hex_78.Thm_GlobalTheory_T_seesaw_pair_plane_descent_first
import Theorems.hex_7c.hex_40.Thm_GlobalTheory_ThK_UnipDom_Additive_incM_mulVec_incV
import Theorems.hex_aa.hex_56.Thm_GlobalTheory_ThetaExpandInv_incM_vecMulVec
import Theorems.hex_b2.hex_ff.Thm_GlobalTheory_ThetaExpandInv_rho_rat_rho_rat
import Theorems.hex_a5.hex_65.Thm_GlobalTheory_ThetaExpandInv_thetaSum_rho_rat
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_UnipLine_incM_mulVec_incV
import Theorems.hex_ea.hex_d0.Thm_GlobalTheory_UnipLine_mat_mul
import Theorems.hex_6c.hex_08.Thm_GlobalTheory_UnipLine_mat_one
import Theorems.hex_c6.hex_54.Thm_GlobalTheory_UnipMassHerm_form_smul_left
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_UnipMass_incM_mulVec_incV
import Theorems.hex_9c.hex_12.Thm_GlobalTheory_UnitarySwap_form_mulVec
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory.UnipThetaTermX
namespace GlobalTheory.UnipThetaTermX
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ (d₂ : ℕ) (H : Plane E n d₂), (d₂ + 2 = n ∧ form σ X.J H.x H.x = 0 ∧ form σ X.J H.y H.y = 0 ∧ form σ X.J H.x H.y = 1 ∧
        (∀ u, form σ X.J (H.ι *ᵥ u) H.x = 0 ∧ form σ X.J (H.ι *ᵥ u) H.y = 0) ∧ Function.Injective H.ι.mulVec) →
    ∀ (V₁ : Spc F E d₂) (M₁ : Model σ V₁ W) (e : Fn F n d →ₗ[ℂ] Fn F d₂ d),
      V₁.J = H.ιᵀ * X.J * H.ι.map σ → M₁.IsGood B.ψ → IsEv B M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e →
    ∀ Ψ ∈ schA F (Fin n × Fin d), ∀ (w : Fin d → E) (γ u : unip σ X H), γ.1 ∈ ratU σ X.J →
      thetaSum F (e (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) (incV F w)) (om ((γ * u).1, 1) Ψ))) = thetaSum F (e (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) (incV F w)) (om (u.1, 1) Ψ))) := by
  intro hKP F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP d₁ W₁ H' i₀ i₁ hH' d₂ H hH V₁ M₁ e hV₁ hM₁ he Ψ hΨ w γ u hγ
  have hev := GlobalTheory.T.seesaw_pair_plane_descent_first hKP F E σ B n d X W M χX χW om r s r' s' hP d₁ W₁ H' i₀ i₁ hH' d₂ H hH V₁ M₁ e hV₁ hM₁ he
  obtain ⟨hn, hxx, hyy, hxy, horth, hinj⟩ := hH
  have hB := hP.base
  have hψ : IsStd B.ψ := hB.std
  have hM := hP.good
  have hS := hP.weil.isUSplitting
  have hσ := GlobalTheory.SiegelSet.sigma_sigma hB.cm
  have rmem : ∀ (z : Matrix (Fin n) (Fin d) (AE F E)) (Φ : Fn F n d), Φ ∈ schA F (Fin n × Fin d) →
      M.co.rho B.ψ z Φ ∈ schA F (Fin n × Fin d) := fun z Φ hΦ => GlobalTheory.HeisSchA.rho_mem_schA M B.ψ hψ z Φ hΦ
  have hYs : om (u.1, 1) Ψ ∈ schA F (Fin n × Fin d) := hS.pres _ _ hΨ
  have hsplit : om ((γ * u).1, 1) Ψ = om (γ.1, 1) (om (u.1, 1) Ψ) := by
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul]; rfl
  obtain ⟨h, hh⟩ := rat_mat (γ.1⁻¹) (inv_mem hγ)
  have hU := unitary_of_rat _ h hh
  have hfix : h *ᵥ H.x = H.x := by
    apply incV_injective (F := F)
    rw [← GlobalTheory.UnipLine.incM_mulVec_incV, ← hh]
    exact unip_fix _ (inv_mem γ.2)
  have hA : Matrix.vecMulVec (incV F H.y) (incV F w) = incM F (Matrix.vecMulVec H.y w) :=
    (GlobalTheory.ThetaExpandInv.incM_vecMulVec H.y w).symm
  have hact : actAB (cA σ) (γ.1, (1 : UA σ W.J)) (incM F (Matrix.vecMulVec (h *ᵥ H.y) w)) =
      Matrix.vecMulVec (incV F H.y) (incV F w) := by
    have e1 : incM F (Matrix.vecMulVec (h *ᵥ H.y) w) = mat γ.1⁻¹ * Matrix.vecMulVec (incV F H.y) (incV F w) := by
      rw [← mul_vecMulVec', hh, hA]
      unfold incM
      rw [Matrix.map_mul]
    rw [e1]
    show mat γ.1 * (mat γ.1⁻¹ * Matrix.vecMulVec (incV F H.y) (incV F w)) * (1 : Matrix (Fin d) (Fin d) (AE F E))ᵀ = _
    rw [Matrix.transpose_one, Matrix.mul_one, ← Matrix.mul_assoc, ← GlobalTheory.UnipLine.mat_mul, mul_inv_cancel,
      GlobalTheory.UnipLine.mat_one, Matrix.one_mul]
  have key1 : M.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) (incV F w)) (om (γ.1, 1) (om (u.1, 1) Ψ)) =
      om (γ.1, 1) (M.co.rho B.ψ (incM F (Matrix.vecMulVec (h *ᵥ H.y) w)) (om (u.1, 1) Ψ)) := by
    rw [hS.impl _ _ _ hYs, hact]
  rw [hsplit, key1, hev γ.1 γ.2 _ (rmem _ _ hYs)]
  obtain ⟨c, t, a, hx⟩ := span_plane X.J hσ hP.herm.herm H.x H.y H.ι hn hxx hyy hxy horth hinj (h *ᵥ H.y)
  have hyx : form σ X.J H.y H.x = 1 := by rw [form_herm_swap hσ hP.herm.herm, hxy, map_one]
  have ht : t = 1 := by
    have e2 : form σ X.J (h *ᵥ H.y) H.x = 1 := by
      conv_lhs => rw [← hfix]
      rw [form_mulVec hU, hyx]
    rw [hx, form_add_left, form_add_left, form_smul_left, form_smul_left, hxx, (horth _).1, hyx] at e2
    linear_combination e2
  rw [ht, one_smul] at hx
  have m1 : M.co.rho B.ψ (incM F (Matrix.vecMulVec H.y w)) (om (u.1, 1) Ψ) ∈ schA F (Fin n × Fin d) := rmem _ _ hYs
  have m2 := rmem (incM F (H.ι * Matrix.vecMulVec a w)) _ m1
  have hiso : incM F (Matrix.vecMulVec H.x (c • w)) ∈
      {u : Matrix (Fin n) (Fin d) (AE F E) | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} :=
    ⟨incV F (c • w), GlobalTheory.ThetaExpandInv.incM_vecMulVec H.x (c • w)⟩
  rw [hx, vecMulVec_split, ← GlobalTheory.ThetaExpandInv.rho_rat_rho_rat M hψ hM, ← GlobalTheory.ThetaExpandInv.rho_rat_rho_rat M hψ hM,
    he.inv _ hiso _ m2, incM_mul_one, he.Heisenberg₂ _ _ m1, GlobalTheory.ThetaExpandInv.thetaSum_rho_rat M₁ hψ hM₁, hA]
end GlobalTheory.UnipThetaTermX
