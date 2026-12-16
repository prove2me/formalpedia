-- Prove2me | solution 1 for GlobalTheory.RedEig.exists_eigBar_eq_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:13:26.760489+00:00
-- url     : https://prove2.me/submissions/fde3fa5b-8425-4c8c-bbb9-d9b680298ec8

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_f7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceRankOneSpanStatement
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTensorResidueNonzeroOfSplitStatement
import Definitions.hex_41.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankEigenspaceEmbeddingOneStatement
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRTensorRangeTensorAction
import Theorems.hex_af.hex_c5.Thm_GlobalTheory_RedEig_rTensor_mul_one_tmul
import Theorems.hex_4e.hex_fd.Thm_GlobalTheory_RedEig_span_rTensor_range_tensorAction
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_RedEig_baseChangeAction_regular_apply
import Theorems.hex_f6.hex_4e.Thm_GlobalTheory_RedEig_exists_generator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_96.hex_2a.Thm_GlobalTheory_CMCurveCompare_exists_generator
import Theorems.hex_fe.hex_57.Thm_GlobalTheory_ConjPermutes_ringHom_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_HTLat_exists_generator
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_53.hex_fe.Thm_GlobalTheory_IndivisibleSection_exists_generator
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_cd.hex_fc.Thm_GlobalTheory_KeyOnPol_exists_generator
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_5c.hex_1c.Thm_GlobalTheory_LevelGroup_ringHom_ext
import Theorems.hex_eb.hex_37.Thm_GlobalTheory_LocM_At_FlP_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_SelfDualGenus_exists_generator
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_57.hex_e7.Thm_GlobalTheory_T_eigenspace_rank_one_span
import Theorems.hex_5a.hex_2a.Thm_GlobalTheory_T_finrank_eigenspace_embedding_one
import Theorems.hex_5c.hex_67.Thm_GlobalTheory_T_rTensor_residue_nonzero_of_split
import Theorems.hex_3a.hex_3e.Thm_GlobalTheory_TameKummer_exists_generator
import Theorems.hex_36.hex_ef.Thm_GlobalTheory_ThetaLocal_exists_generator
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
open GlobalTheory GlobalTheory.RedEig
namespace GlobalTheory.RedEig
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p) (τ : PsiT D),
  ∃ ε : ct.kbar ⊗[ℤ] 𝓞 D.host.E, ε ≠ 0 ∧
    (∀ a : 𝓞 D.host.E, ε * ((1 : ct.kbar) ⊗ₜ[ℤ] a) = ct.ρ₀ (embV κ.c ct.W (embOf D τ) a) • ε) ∧
    ct.eigBar τ = LinearMap.range (tensorAction (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) ε) := by
  intro D A N j S κ p ct τ
  let σ : (D.host.E →+* ℂ) → 𝓞 D.host.E →+* ct.V₀ := fun i => embV κ.c ct.W i
  have hσ : Function.Injective σ := by
    intro i i' h
    refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 D.host.E)) (RingHom.ext fun a => ?_)
    have := congrArg (fun g : 𝓞 D.host.E →+* ct.V₀ => (((g a : ct.V₀) : κ.c.F) : ℂ)) h
    exact this
  have hc : Fintype.card (D.host.E →+* ℂ) = Module.finrank ℚ D.host.E := NumberField.Embeddings.card _ _
  have h1 := GlobalTheory.T.finrank_eigenspace_embedding_one σ hσ hc (embOf D τ)
  set P := eigenSub (baseChangeAction ct.V₀ (Module.toModuleEnd ℤ (𝓞 D.host.E) : 𝓞 D.host.E →+* Module.End ℤ (𝓞 D.host.E))) (σ (embOf D τ)) with hP
  have : Module.Free ct.V₀ P := free_eigenSub_of_valuationRing _ _
  have : Module.Finite ct.V₀ P := finite_eigenSub_of_valuationRing _ _
  obtain ⟨Q, hQ⟩ := exists_isCompl_eigenSub_of_valuationRing
    (baseChangeAction ct.V₀ (Module.toModuleEnd ℤ (𝓞 D.host.E) : 𝓞 D.host.E →+* Module.End ℤ (𝓞 D.host.E))) (σ (embOf D τ))
  obtain ⟨e, he, hle, f, hf⟩ := exists_generator P h1 hQ
  have heig : ∀ a : 𝓞 D.host.E, e * ((1 : ct.V₀) ⊗ₜ[ℤ] a) = σ (embOf D τ) a • e := fun a => by
    rw [← baseChangeAction_regular_apply]; exact mem_eigenSub.1 he a
  have hρ : ∀ x, ct.ρ₀ x = 0 → x ∈ IsLocalRing.maximalIdeal ct.V₀ := fun x hx => by
    rw [At.ρ₀, RingHom.comp_apply] at hx
    exact (IsLocalRing.residue_eq_zero_iff x).1 ((algebraMap (IsLocalRing.ResidueField ct.V₀) ct.kbar).injective (hx.trans (map_zero _).symm))
  have : Module.Finite (𝓞 D.host.E) S.Dw.La := S.Dw.fin
  have : Module.Projective (𝓞 D.host.E) S.Dw.La := S.Dw.proj
  refine ⟨ct.ρ₀.toIntAlgHom.toLinearMap.rTensor _ e, GlobalTheory.T.rTensor_residue_nonzero_of_split ct.ρ₀ hρ e f hf, rTensor_mul_one_tmul ct.ρ₀ _ e heig, ?_⟩
  rw [At.eigBar, At.eigLat, GlobalTheory.T.eigenspace_rank_one_span (σ (embOf D τ)) e he hle]
  exact span_rTensor_range_tensorAction ct.ρ₀ e
end GlobalTheory.RedEig
