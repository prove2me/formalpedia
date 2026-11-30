-- Prove2me | solution 1 for GlobalTheory.CompactDS.HasModel.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:38:22.364217+00:00
-- url     : https://prove2.me/submissions/306780a1-1244-49e2-82f5-5b086fcf96b5

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_CompactDS_kset_eq
import Theorems.hex_15.hex_5d.Thm_GlobalTheory_CompactDS_ujset_eq
import Theorems.hex_21.hex_b5.Thm_GlobalTheory_CompactDS_exists_type
import Theorems.hex_60.hex_97.Thm_GlobalTheory_CompactDS_compress_type
import Theorems.hex_86.hex_b1.Thm_GlobalTheory_CompactDS_chr_inj
import Theorems.hex_2e.hex_b0.Thm_GlobalTheory_CompactDS_torus_mem
import Theorems.hex_cc.hex_a0.Thm_GlobalTheory_CompactDS_HasModel_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}
namespace GlobalTheory.CompactDS
namespace HasModel
theorem _root_.solution {Λ : Fin N → ℝ} (h : HasModel Λ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)), Nontrivial H ∧ FiniteDimensional ℂ H ∧
      IsURepOn (UJset (allPos N)) σ ∧ IsKTypeOf (allPos N) σ Λ ⊤ := by
  obtain ⟨ι, _, _, ρ, wt, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  let T : Matrix (Fin N) (Fin N) ℂ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    fun g => Matrix.toEuclideanCLM (𝕜 := ℂ) (ρ g)
  have hT : ∀ g x, (T g x).ofLp = ρ g *ᵥ x.ofLp := fun g x => rfl
  have hmul : ∀ a b, T (a * b) = (T a).comp (T b) := fun a b => by
    simp only [T, h2, map_mul]; rfl
  have hone : T 1 = 1 := by simp only [T, h1, map_one]
  have hadj : ∀ g x y, ⟪y, T g x⟫_ℂ = ⟪T gᴴ y, x⟫_ℂ := by
    intro g x y
    have : T gᴴ = ContinuousLinearMap.adjoint (T g) := by
      simp only [T, h3]
      rw [← Matrix.star_eq_conjTranspose, map_star]; rfl
    rw [this, ContinuousLinearMap.adjoint_inner_left]
  have hU : IsURepOn (UJset (allPos N)) T := by
    rw [ujset_eq]
    refine ⟨⟨hone, fun a _ b _ => hmul a b⟩, fun g hg x => ?_, fun x => ?_⟩
    · have hg' : gᴴ * g = 1 := Matrix.mem_unitaryGroup_iff'.1 hg
      have := hadj g x (T g x)
      rw [← ContinuousLinearMap.comp_apply, ← hmul, hg', hone, ContinuousLinearMap.one_apply,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      have h' : ‖T g x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'
    · refine (PiLp.continuous_toLp 2 fun _ : ι => ℂ).comp_continuousOn
        (f := fun g => ρ g *ᵥ x.ofLp) (continuousOn_pi.2 fun i => ?_)
      exact continuousOn_finset_sum _ fun j _ => (h4 i j).mul continuousOn_const
  let v₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  let W : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (Set.range fun g => T g v₀)
  have hW : IsKStableOn (allPos N) T W := by
    intro g _ x hx
    have : W.map (T g : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) ≤ W := by
      rw [Submodule.map_span_le]
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨g * a, by simp only [hmul]; rfl⟩
    exact this ⟨x, hx, rfl⟩
  have hsupp : ∀ x ∈ W, ∀ i, ¬ CDom (allPos N) (wt i) Λ → x i = 0 := by
    intro x hx i hi
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      by_contra h0
      exact hi (h8 g i h0)
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  obtain ⟨S, hS⟩ := exists_type T hadj Λ W hW
    ⟨v₀, Submodule.subset_span ⟨1, by simp only [hone]; rfl⟩, fun h => h6 (congrArg WithLp.ofLp h),
      fun θ _ => WithLp.ofLp_injective 2 (h7 θ)⟩ (by
    intro μ x hx hx0 hw
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx0 (by ext i; exact h i)
    have : μ = wt i := by
      refine chr_inj fun θ => ?_
      have e := congrFun (congrArg WithLp.ofLp (hw θ (by rw [kset_eq]; exact torus_mem θ))) i
      change (ρ (torus θ) *ᵥ x.ofLp) i = chr μ θ * x i at e
      rw [h5, Matrix.mulVec_diagonal] at e
      exact (mul_right_cancel₀ hi e).symm
    rw [this]
    by_contra hc
    exact hi (hsupp x hx i hc))
  obtain ⟨a, b, c⟩ := compress_type hU hS
  exact ⟨S, inferInstance, inferInstance, compress T S, a, inferInstance, b, c⟩
end HasModel
end GlobalTheory.CompactDS
