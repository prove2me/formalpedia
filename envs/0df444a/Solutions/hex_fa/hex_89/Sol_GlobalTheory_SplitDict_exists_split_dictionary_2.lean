-- Prove2me | solution 2 for GlobalTheory.SplitDict.exists_split_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:14:50.65767+00:00
-- url     : https://prove2.me/submissions/2451d2d4-872a-49a5-a50c-a9c547f2521a

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicLatticeAtFinitePlaceIffInert
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_60.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalDictionarySplitPlace
import Theorems.hex_5d.hex_33.Thm_GlobalTheory_SplitDict_nonempty_emb
import Theorems.hex_80.hex_64.Thm_GlobalTheory_SplitDict_piW_apply
import Theorems.hex_19.hex_c9.Thm_GlobalTheory_SplitDict_piW_cA
import Theorems.hex_a1.hex_ec.Thm_GlobalTheory_SplitDict_piW_algebraMap
import Theorems.hex_5d.hex_59.Thm_GlobalTheory_SplitDict_piW_inclR
import Theorems.hex_95.hex_21.Thm_GlobalTheory_SplitDict_mem_latAt_iff
import Theorems.hex_be.hex_77.Thm_GlobalTheory_SplitDict_exists_gram
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6e.hex_87.Thm_GlobalTheory_AdelicU_comp_conj_conj
import Theorems.hex_a0.hex_c4.Thm_GlobalTheory_AdelicU_exists_isSplitBasis
import Theorems.hex_d5.hex_0b.Thm_GlobalTheory_AdelicU_split_ext
import Theorems.hex_48.hex_a6.Thm_GlobalTheory_Algebraise_Rel_mem_iff
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e8.hex_64.Thm_GlobalTheory_FockCompare_piW_apply
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_7e.hex_4c.Thm_GlobalTheory_IdemPrime_mem_iff
import Theorems.hex_aa.hex_15.Thm_GlobalTheory_InertLocField_at_iff
import Theorems.hex_c0.hex_76.Thm_GlobalTheory_InertLocField_at_liftT
import Theorems.hex_87.hex_51.Thm_GlobalTheory_InertLocField_evT_liftT
import Theorems.hex_1e.hex_6b.Thm_GlobalTheory_InertSphLat_mem_latAt_iff
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a3.hex_65.Thm_GlobalTheory_LFun_InertChart_exists_gram
import Theorems.hex_a6.hex_11.Thm_GlobalTheory_LFun_InertChart_mem_latAt_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_17.hex_29.Thm_GlobalTheory_Mem_FieldsLaws_unram
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_ec.hex_22.Thm_GlobalTheory_UnitarySplit_mem_iff
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitDict
open GlobalTheory.InertLocField
namespace GlobalTheory.SplitDict
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    {d : ℕ} (W : Spc F E d) (r s : ℕ), B.IsGood σ → W.IsSkew σ B r s →
    ∀ (v : Pl F), (∀ w : HeightOneSpectrum (𝓞 E), ¬ Formalism.UG.IsInertAt F E v w) → PsiUnr B.ψ v →
    ∃ (π₁ π₂ : AE F E →+* Fv F v) (b₁ b₂ : GL (Fin d) (Fv F v)),
      ((∀ z, π₁ (cA σ z) = π₂ z) ∧ (∀ z, π₂ (cA σ z) = π₁ z) ∧
      (∀ a : AF F, π₁ (algebraMap (AF F) (AE F E) a) = evFin F v a) ∧
      (∀ a : AF F, π₂ (algebraMap (AF F) (AE F E) a) = evFin F v a) ∧
      (∀ z : AE F E, At (evFin F v) z → π₁ z = 0 → π₂ z = 0 → z = 0) ∧
      (∀ x₁ x₂ : Fv F v, ∃ z : AE F E, At (evFin F v) z ∧ π₁ z = x₁ ∧ π₂ z = x₂) ∧
      (∀ z : Fin d → AE F E, z ∈ GlobalTheory.InertSph.latAt W v ↔ At (evFin F v) z ∧
        (∀ i, (((b₁⁻¹ : GL (Fin d) (Fv F v)) : Matrix (Fin d) (Fin d) (Fv F v)) *ᵥ fun j => π₁ (z j)) i ∈
          v.adicCompletionIntegers F) ∧
        (∀ i, (((b₂⁻¹ : GL (Fin d) (Fv F v)) : Matrix (Fin d) (Fin d) (Fv F v)) *ᵥ fun j => π₂ (z j)) i ∈
          v.adicCompletionIntegers F))) ∧
      ∃ S : Matrix (Fin d) (Fin d) (v.adicCompletionIntegers F), IsUnit S.det ∧
        S.map (fun x => (x : Fv F v)) =
          (b₁ : Matrix (Fin d) (Fin d) (Fv F v))ᵀ * (incM F W.J).map π₁ * (b₂ : Matrix (Fin d) (Fin d) (Fv F v)) := by
  intro F E _ _ _ _ _ σ B d W r s hB hW v hv hu
  haveI := hB.unram
  haveI := hW.lat
  have h := hB.cm
  obtain ⟨τ⟩ := nonempty_emb h v hv
  obtain ⟨b₁, h₁⟩ := exists_isSplitBasis τ W.L h
  obtain ⟨b₂, h₂⟩ := exists_isSplitBasis (τ.comp σ) W.L h
  refine ⟨piW τ, piW (τ.comp σ), b₁, b₂, ⟨piW_cA τ σ, fun z => ?_, piW_algebraMap τ, piW_algebraMap _,
    fun z hz e₁ e₂ => ?_, fun x₁ x₂ => ?_, fun z => ?_⟩, ?_⟩
  · rw [piW_cA, comp_conj_conj h]
  · obtain ⟨y, rfl⟩ := (at_iff v z).1 hz
    rw [piW_apply, evT_liftT] at e₁ e₂
    rw [split_ext h τ (y := y) (z := 0) (by rw [e₁, map_zero]) (by rw [e₂, map_zero]), map_zero]
  · refine ⟨liftT E v ((splitAlgEquiv h τ).symm (x₁, x₂)), at_liftT v _, ?_, ?_⟩
    · rw [piW_apply, evT_liftT, splitProj_symm]
    · rw [piW_apply, evT_liftT, splitProj_comp_symm]
  · rw [mem_latAt_iff, mem_latLoc_iff_split τ h, h₁.mem_iff, h₂.mem_iff]
    rfl
  · have e : (incM F W.J).map (piW τ) = W.J.map τ := Matrix.ext fun i j => piW_inclR τ (W.J i j)
    rw [e]
    exact exists_gram hB hW hu τ h₁ h₂
end GlobalTheory.SplitDict
