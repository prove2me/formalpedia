-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:27:32.084757+00:00
-- url     : https://prove2.me/submissions/d9aeca1e-30d1-4ac7-bc70-dd27d279972e

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabiliserSplittingAdelic
import Theorems.hex_a8.hex_de.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_hv
import Theorems.hex_0c.hex_62.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_nM
import Theorems.hex_c3.hex_5e.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_continuous_stab_iff
import Theorems.hex_a2.hex_ae.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_move_w
import Theorems.hex_6b.hex_ce.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_move_alt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_sigR_sigR
import Theorems.hex_aa.hex_94.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_sigR_tmul
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_WittE_IsIsom_comp
import Theorems.hex_4f.hex_67.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_nP
import Theorems.hex_83.hex_4a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_halfR_add
import Theorems.hex_39.hex_91.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_sigR_halfR
import Theorems.hex_2a.hex_00.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_z_half
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_e3.hex_2c.Thm_GroundTheory_Automorphic_SqNorm_mul
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {R σ J}
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
theorem _root_.solution [CharZero E] [IsTopologicalRing (R ⊗[F] E)] [ContinuousSMul R (R ⊗[F] E)]
    (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j) (h2 : Module.finrank F E = 2)
    {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ) (hsc : Continuous (sigR R σ))
    {C : Set (R ⊗[F] E)} (hC : IsCompact C) (hCc : ∀ a, ∃ α : E, a - inclR R α ∈ C)
    {C₀ : Set R} (hC₀ : IsCompact C₀) (hC₀c : ∀ a, ∃ x : F, a - algebraMap F R x ∈ C₀) :
    ∃ K : Set (stabilizer₂ R σ J), IsCompact K ∧ ∀ m ∈ (piR R σ J).ker,
      ∃ γ ∈ ratP R σ J, piR R σ J γ = 1 ∧ γ * m ∈ K := by
  have hsR := HaarCoord.sigR_sigR R hσ
  have hJR := JR_herm R σ J hJ
  have hH := halfR_add (F := F) (E := E) R
  have hHs := sigR_halfR (F := F) (E := E) R σ
  have hskew : ∀ c : R, sigR R σ (c ⊗ₜ[F] δ) = -(c ⊗ₜ[F] δ) := fun c => by
    rw [HaarCoord.sigR_tmul, hσδ, TensorProduct.tmul_neg]
  let f : (Fin M → R ⊗[F] E) × R → stabilizer₂ R σ J := fun q =>
    nP hσ hJ q.1 (q.2 ⊗ₜ[F] δ - halfR F E R * hv (sigR R σ) (JR R J) q.1 q.1)
      (z_half hsR hJR hH hHs (hskew q.2) q.1)
  have hfst : Continuous fun q : (Fin M → R ⊗[F] E) × R => q.1 := continuous_fst
  have hcz : Continuous fun q : (Fin M → R ⊗[F] E) × R =>
      q.2 ⊗ₜ[F] δ - halfR F E R * hv (sigR R σ) (JR R J) q.1 q.1 := by
    have h1 : Continuous fun q : (Fin M → R ⊗[F] E) × R => q.2 ⊗ₜ[F] δ := by
      have e : (fun q : (Fin M → R ⊗[F] E) × R => q.2 ⊗ₜ[F] δ) =
          fun q => q.2 • ((1 : R) ⊗ₜ[F] δ) := by
        funext q
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      exact (continuous_snd : Continuous fun q : (Fin M → R ⊗[F] E) × R => q.2).smul
        (continuous_const (y := (1 : R) ⊗ₜ[F] δ))
    have h3 : Continuous fun q : (Fin M → R ⊗[F] E) × R => hv (sigR R σ) (JR R J) q.1 q.1 :=
      continuous_hv hsc _ hfst hfst
    exact h1.sub (continuous_const.mul h3)
  have hf : Continuous f := by
    rw [continuous_stab_iff]
    exact ⟨continuous_nM hsc _ hfst hcz, continuous_nM hsc _ hfst.neg (hsc.comp hcz)⟩
  refine ⟨f '' ((Set.univ.pi fun _ => C) ×ˢ C₀),
    ((isCompact_univ_pi fun _ => hC).prod hC₀).image hf, fun m hm => ?_⟩
  obtain ⟨w, z, hz, rfl⟩ := exists_nP hσ hJ hm
  obtain ⟨γ₀, hr₀, hk₀, w₁, z₁, hz₁, e₁, hw₁⟩ := exists_move_w hσ hJ hCc w z hz
  obtain ⟨γ₁, hr₁, hk₁, c, hc, e₂⟩ := exists_move_alt hσ hJ h2 hδ hσδ hC₀c w₁ z₁ hz₁
  refine ⟨γ₁ * γ₀, mul_mem hr₁ hr₀, by
    rw [map_mul, MonoidHom.mem_ker.1 hk₀, MonoidHom.mem_ker.1 hk₁, mul_one], ?_⟩
  refine ⟨(w₁, c), ⟨fun i _ => hw₁ i, hc⟩, ?_⟩
  rw [mul_assoc, e₁, e₂]
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
