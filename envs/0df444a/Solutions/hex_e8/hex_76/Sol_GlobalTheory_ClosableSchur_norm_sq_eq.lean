-- Prove2me | solution 1 for GlobalTheory.ClosableSchur.norm_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:07:00.951881+00:00
-- url     : https://prove2.me/submissions/ff17433a-d4dc-4647-8940-4059eaab573b

import Mathlib
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerOfNormEq
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_ClosableSchur_abstract
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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



set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.ClosableSchur
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.ClosableSchur
theorem _root_.solution : ∀ (ι H E : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : ι → (H →L[ℂ] H)) (D : Submodule ℂ H), (∀ i v, ‖ρ i v‖ = ‖v‖) → (∀ i, ∃ j, (∀ v, ρ j (ρ i v) = v) ∧ ∀ v, ρ i (ρ j v) = v) → (∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ i, ∀ v ∈ S, ρ i v ∈ S) → S = ⊥ ∨ S = ⊤) → (∀ i, ∀ v ∈ D, ρ i v ∈ D) → ∀ A : H →ₗ[ℂ] E, (∀ i, ∀ w ∈ D, ‖A (ρ i w)‖ = ‖A w‖) → (∀ (u : ℕ → H) (f : E), (∀ i, u i ∈ D) → Tendsto u atTop (𝓝 0) → Tendsto (fun i => A (u i)) atTop (𝓝 f) → f = 0) → ∃ c : ℝ, ∀ w ∈ D, ‖A w‖ ^ 2 = c * ‖w‖ ^ 2 := by
  intro ι H E _ _ _ _ _ _ ρ D hn hinv hirr hD A hA hcl
  classical
  let g : D →ₗ[ℂ] WithLp 2 (H × E) :=
    (WithLp.linearEquiv 2 ℂ (H × E)).symm.toLinearMap ∘ₗ (D.subtype.prod (A ∘ₗ D.subtype))
  have hg : ∀ w : D, g w = WithLp.toLp 2 ((w : H), A w) := fun w => rfl
  let G : Submodule ℂ (WithLp 2 (H × E)) := LinearMap.range g
  let K : Submodule ℂ (WithLp 2 (H × E)) := G.topologicalClosure
  have : CompleteSpace K := G.isClosed_topologicalClosure.completeSpace_coe
  let J : K →L[ℂ] H := (WithLp.fstL 2 ℂ H E) ∘L K.subtypeL
  have hJapp : ∀ γ : K, J γ = (γ : WithLp 2 (H × E)).fst := fun γ => rfl
  let s : D → K := fun w => ⟨g w, G.le_topologicalClosure (LinearMap.mem_range_self g w)⟩
  have hJs : ∀ w, J (s w) = w := fun w => rfl
  have hns : ∀ x : D, ‖s x‖ ^ 2 = ‖(x : H)‖ ^ 2 + ‖A x‖ ^ 2 := fun x =>
    WithLp.prod_norm_sq_eq_of_L2 (g x)
  have hsn : ∀ i (w : D), ‖s ⟨ρ i w, hD i w w.2⟩‖ = ‖s w‖ := by
    intro i w
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hns, hns]
    show ‖ρ i w‖ ^ 2 + ‖A (ρ i w)‖ ^ 2 = _
    rw [hn, hA i w w.2]
  have hs : DenseRange s := by
    rw [Metric.denseRange_iff]
    intro γ ε hε
    have hmem : (γ : WithLp 2 (H × E)) ∈ closure (G : Set (WithLp 2 (H × E))) := by
      rw [← Submodule.topologicalClosure_coe]
      exact γ.2
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.mp hmem ε hε
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hb
    exact ⟨w, hd⟩
  have hJ : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro γ hγ
    have hmem : (γ : WithLp 2 (H × E)) ∈ closure (G : Set (WithLp 2 (H × E))) := by
      rw [← Submodule.topologicalClosure_coe]
      exact γ.2
    obtain ⟨x, hxG, hx⟩ := mem_closure_iff_seq_limit.mp hmem
    choose w hw using fun n => LinearMap.mem_range.mp (hxG n)
    have h1 : Tendsto (fun n => ((w n : D) : H)) atTop (𝓝 0) := by
      have := ((WithLp.fstL 2 ℂ H E).continuous.tendsto _).comp hx
      have h0 : (WithLp.fstL 2 ℂ H E) (γ : WithLp 2 (H × E)) = 0 := hγ
      rw [h0] at this
      refine this.congr (fun n => ?_)
      simp only [Function.comp_apply, ← hw n, hg]
      rfl
    have h2 : Tendsto (fun n => A ((w n : D) : H)) atTop (𝓝 (γ : WithLp 2 (H × E)).snd) := by
      have := ((WithLp.sndL 2 ℂ H E).continuous.tendsto _).comp hx
      refine this.congr (fun n => ?_)
      simp only [Function.comp_apply, ← hw n, hg]
      rfl
    have h3 := hcl (fun n => ((w n : D) : H)) _ (fun n => (w n).2) h1 h2
    have h4 : (γ : WithLp 2 (H × E)).fst = 0 := hγ
    apply Subtype.ext
    have h5 : ‖(γ : WithLp 2 (H × E))‖ ^ 2 = 0 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, h3, h4]
      simp
    simpa using h5
  obtain ⟨c, hc⟩ := abstract (H := H) ρ D hn hinv hirr hD J hJ s hs hJs hsn
  refine ⟨(1 - c) / c, fun w hw => ?_⟩
  have h : ‖w‖ ^ 2 = c * (‖w‖ ^ 2 + ‖A w‖ ^ 2) := by
    have := hc (s ⟨w, hw⟩)
    rw [hJs, hns] at this
    exact this
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul] at h
    have hw0 : w = 0 := by simpa using h
    subst hw0
    simp
  · rw [div_mul_eq_mul_div, eq_div_iff hc0]
    linear_combination (-1 : ℝ) * h
end GlobalTheory.ClosableSchur
