-- Prove2me | solution 1 for GlobalTheory.ClosableSchur.abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:53:00.55536+00:00
-- url     : https://prove2.me/submissions/24f38b34-9906-4aac-9c4c-0f033a29cce3

import Mathlib
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerOfNormEq
import Theorems.hex_eb.hex_80.Thm_GlobalTheory_ClosableSchur_inner_of_norm_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_19.Thm_GlobalTheory_hilbert_schur_of_adjoint_closed
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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


section
open Filter
open scoped InnerProductSpace Topology
namespace GlobalTheory.ClosableSchur
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private lemma exists_isometry_extension_of_dense_of_norm_eq {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
    (V : Submodule ℂ K) (hV : Dense (V : Set K)) (u : V →ₗ[ℂ] K) (hu : ∀ v, ‖u v‖ = ‖v‖) :
    ∃ U : K →L[ℂ] K, (∀ v : V, U v = u v) ∧ ∀ γ, ‖U γ‖ = ‖γ‖ := by
  let uc : V →L[ℂ] K := u.mkContinuous 1 (fun v => by rw [hu, one_mul])
  have hd : DenseRange V.subtypeL := by
    have hr : Set.range (V.subtypeL : V → K) = (V : Set K) := by
      ext x
      simp
    rw [DenseRange, hr]
    exact hV
  have hi : IsUniformInducing V.subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
  have heq : ∀ v : V, uc.extend V.subtypeL v = u v := fun v => by
    have := ContinuousLinearMap.extend_eq uc hd hi v
    simpa [uc] using this
  refine ⟨uc.extend V.subtypeL, heq, fun γ => ?_⟩
  have hfun := hd.equalizer (g := fun γ => ‖uc.extend V.subtypeL γ‖) (h := fun γ => ‖γ‖)
    (continuous_norm.comp (ContinuousLinearMap.continuous _)) continuous_norm
    (funext fun v => by
      simp only [Function.comp_apply]
      rw [ContinuousLinearMap.extend_eq uc hd hi v]
      simp [uc, hu])
  exact congr_fun hfun γ
end GlobalTheory.ClosableSchur
end

set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.ClosableSchur
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.ClosableSchur
theorem _root_.solution {ι K : Type} [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ρ : ι → (H →L[ℂ] H)) (D : Submodule ℂ H) (hn : ∀ i v, ‖ρ i v‖ = ‖v‖)
    (hinv : ∀ i, ∃ j, (∀ v, ρ j (ρ i v) = v) ∧ ∀ v, ρ i (ρ j v) = v)
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ i, ∀ v ∈ S, ρ i v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hD : ∀ i, ∀ v ∈ D, ρ i v ∈ D) (J : K →L[ℂ] H) (hJ : Function.Injective J) (s : D → K)
    (hs : DenseRange s) (hJs : ∀ w, J (s w) = w)
    (hsn : ∀ i (w : D), ‖s ⟨ρ i w, hD i w w.2⟩‖ = ‖s w‖) :
    ∃ c : ℝ, ∀ γ : K, ‖J γ‖ ^ 2 = c * ‖γ‖ ^ 2 := by
  classical
  have hadd : ∀ a b : D, s (a + b) = s a + s b := fun a b =>
    hJ (by rw [map_add, hJs, hJs, hJs, Submodule.coe_add])
  have hsmul : ∀ (c : ℂ) (a : D), s (c • a) = c • s a := fun c a =>
    hJ (by rw [map_smul, hJs, hJs, Submodule.coe_smul])
  let sl : D →ₗ[ℂ] K := { toFun := s, map_add' := hadd, map_smul' := hsmul }
  have hinj : Function.Injective sl := fun a b hab => by
    apply Subtype.ext
    rw [← hJs a, ← hJs b]
    exact congrArg J hab
  let e := LinearEquiv.ofInjective sl hinj
  have he : ∀ w : D, e.symm ⟨s w, LinearMap.mem_range_self sl w⟩ = w := fun w => by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    simp [e, sl]
  have hVd : Dense ((LinearMap.range sl : Submodule ℂ K) : Set K) := by
    rw [LinearMap.coe_range]
    exact hs
  have hU : ∀ i, ∃ U : K →L[ℂ] K, (∀ w : D, U (s w) = s ⟨ρ i w, hD i w w.2⟩) ∧
      ∀ γ, ‖U γ‖ = ‖γ‖ := by
    intro i
    let r : D →ₗ[ℂ] D := (ρ i).toLinearMap.restrict (fun x hx => hD i x hx)
    let u : LinearMap.range sl →ₗ[ℂ] K := sl ∘ₗ r ∘ₗ e.symm.toLinearMap
    have hu : ∀ w : D, u ⟨s w, LinearMap.mem_range_self sl w⟩ = s ⟨ρ i w, hD i w w.2⟩ :=
      fun w => by
        simp only [u, LinearMap.comp_apply, LinearEquiv.coe_coe, he]
        rfl
    obtain ⟨U, hUeq, hUn⟩ := exists_isometry_extension_of_dense_of_norm_eq _ hVd u (fun v => by
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp v.2
      have hv : v = ⟨s w, LinearMap.mem_range_self sl w⟩ := Subtype.ext hw.symm
      rw [hv, hu, hsn]
      rfl)
    refine ⟨U, fun w => ?_, hUn⟩
    have := hUeq ⟨s w, LinearMap.mem_range_self sl w⟩
    rw [hu] at this
    exact this
  choose U hUs hUn using hU
  have hUinv : ∀ i j, (∀ v, ρ i (ρ j v) = v) → ∀ γ, U i (U j γ) = γ := by
    intro i j hij γ
    have := hs.equalizer (g := fun γ => U i (U j γ)) (h := id)
      ((U i).continuous.comp (U j).continuous) continuous_id (funext fun w => by
        simp only [Function.comp_apply, id]
        rw [hUs j w, hUs i]
        congr 1
        exact Subtype.ext (hij w))
    exact congr_fun this γ
  have hJU : ∀ i γ, J (U i γ) = ρ i (J γ) := by
    intro i γ
    have := hs.equalizer (g := fun γ => J (U i γ)) (h := fun γ => ρ i (J γ))
      (J.continuous.comp (U i).continuous) ((ρ i).continuous.comp J.continuous)
      (funext fun w => by
        simp only [Function.comp_apply]
        rw [hUs i w, hJs, hJs])
    exact congr_fun this γ
  have hadj : ∀ i x, ContinuousLinearMap.adjoint J (ρ i x) = U i (ContinuousLinearMap.adjoint J x) := by
    intro i x
    obtain ⟨j, _, hij⟩ := hinv i
    apply ext_inner_right ℂ
    intro γ
    rw [ContinuousLinearMap.adjoint_inner_left]
    conv_rhs => rw [← hUinv i j hij γ]
    rw [inner_of_norm_eq (U i) (hUn i) (ContinuousLinearMap.adjoint J x) (U j γ),
      ContinuousLinearMap.adjoint_inner_left, hJU j,
      ← inner_of_norm_eq (ρ i) (hn i) x (ρ j (J γ)), hij]
  have hadjρ : ∀ i, ∃ i', ρ i' = ContinuousLinearMap.adjoint (ρ i) := by
    intro i
    obtain ⟨j, _, hij⟩ := hinv i
    refine ⟨j, ?_⟩
    ext v
    apply ext_inner_right ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_of_norm_eq (ρ i) (hn i) (ρ j v) w, hij]
  let T : H →L[ℂ] H := J ∘L ContinuousLinearMap.adjoint J
  have hcomm : ∀ i, T ∘L ρ i = ρ i ∘L T := by
    intro i
    ext x
    simp only [T, ContinuousLinearMap.comp_apply]
    rw [hadj, hJU]
  obtain ⟨c, hc⟩ := hilbert_schur_of_adjoint_closed ι H ρ hadjρ hirr T hcomm
  have hJJ : ∀ γ, ContinuousLinearMap.adjoint J (J γ) = c • γ := by
    intro γ
    apply hJ
    have := congrArg (fun T' : H →L[ℂ] H => T' (J γ)) hc
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply] at this
    rw [this, map_smul]
  refine ⟨c.re, fun γ => ?_⟩
  have h1 : (⟪γ, γ⟫_ℂ).re = ‖γ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) γ
  have h2 : (⟪γ, γ⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) γ
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (J γ), ← ContinuousLinearMap.adjoint_inner_left J γ (J γ), hJJ,
    inner_smul_left, RCLike.re_to_complex, Complex.mul_re, Complex.conj_re, Complex.conj_im, h1, h2]
  ring
end GlobalTheory.ClosableSchur
