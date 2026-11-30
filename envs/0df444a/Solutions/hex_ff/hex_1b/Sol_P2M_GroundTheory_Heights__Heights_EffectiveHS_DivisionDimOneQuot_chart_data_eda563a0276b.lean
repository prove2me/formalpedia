-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_chart_data_eda563a0276b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:04:24.214436+00:00
-- url     : https://prove2.me/submissions/49149dee-b0d6-41f9-a928-fb9131431207

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_03.hex_53.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_local_quot_27f3fa131643
import Theorems.hex_1c.hex_13.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_det_fin_one_4978b9db05fa
import Theorems.hex_e8.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_s_mem_efcf46857add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) (hfil : IsFil X.A Z.s F m)
    {x₀ : X.U} (hx₀ : x₀ ∈ zeroSet X.A Z.s) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q (coordFin1 (X.A.chart (chartIdx X.A x₀) x₀)) ∧
      (∀ᶠ x in 𝓝 x₀, F (chartIdx X.A x₀) x =
        Z.s 0 (chartIdx X.A x₀) x ^ m * Q (coordFin1 (X.A.chart (chartIdx X.A x₀) x))) ∧
      ∀ᶠ x in 𝓝[≠] x₀, Z.s 0 (chartIdx X.A x₀) x ≠ 0 := by
  have hx₀c : x₀ ∈ (X.A.chart (chartIdx X.A x₀)).source := Classical.choose_spec (X.A.cover x₀)
  have hfil' := hfil x₀ hx₀
  have hnd : sJac X.A Z.s (chartIdx X.A x₀) x₀ ≠ 0 := Z.nondeg x₀ hx₀
  have hz : Z.s 0 (chartIdx X.A x₀) x₀ = 0 := hx₀ 0
  generalize chartIdx X.A x₀ = c at hx₀c hfil' hnd hz ⊢
  set φ := X.A.chart c with hφ
  have hy₀ : φ x₀ ∈ φ.target := φ.map_source hx₀c
  have hl : φ.symm (φ x₀) = x₀ := φ.left_inv hx₀c
  have hs := s_mem Z
  have hFa : AnalyticAt ℂ (F c ∘ φ.symm) (φ x₀) :=
    hF.1 c c (φ x₀) ⟨hy₀, by show φ.symm (φ x₀) ∈ φ.source; rw [hl]; exact hx₀c⟩
  have hsa : AnalyticAt ℂ (Z.s 0 c ∘ φ.symm) (φ x₀) :=
    hs.1 c c (φ x₀) ⟨hy₀, by show φ.symm (φ x₀) ∈ φ.source; rw [hl]; exact hx₀c⟩
  set z₀ := coordFin1 (φ x₀) with hz₀def
  have hz₀ : coordFin1.symm z₀ = φ x₀ := coordFin1.symm_apply_apply _
  have hsymm : AnalyticAt ℂ (fun w : ℂ => coordFin1.symm w) z₀ :=
    (coordFin1.symm : ℂ →L[ℂ] (Fin 1 → ℂ)).analyticAt z₀
  have hfa : AnalyticAt ℂ (fun w => F c (φ.symm (coordFin1.symm w))) z₀ :=
    hFa.comp_of_eq hsymm hz₀
  have hσa : AnalyticAt ℂ (fun w => Z.s 0 c (φ.symm (coordFin1.symm w))) z₀ :=
    hsa.comp_of_eq hsymm hz₀
  have hσ0 : (fun w => Z.s 0 c (φ.symm (coordFin1.symm w))) z₀ = 0 := by
    show Z.s 0 c (φ.symm (coordFin1.symm z₀)) = 0
    rw [hz₀, hl]
    exact hz

  let G : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun z i => Z.s i c (φ.symm z)
  have hGa : AnalyticAt ℂ G (φ x₀) := by
    rw [analyticAt_pi_iff]
    intro i
    rw [Subsingleton.elim i 0]
    exact hsa
  have hGd : HasFDerivAt G (fderiv ℂ G (φ x₀)) (coordFin1.symm z₀) := by
    rw [hz₀]; exact hGa.differentiableAt.hasFDerivAt
  have h2 := ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).hasFDerivAt).comp z₀
    (hGd.comp z₀ (coordFin1.symm : ℂ →L[ℂ] (Fin 1 → ℂ)).hasFDerivAt)
  have hσd : HasDerivAt (fun w => Z.s 0 c (φ.symm (coordFin1.symm w)))
      (fderiv ℂ G (φ x₀) (fun _ => 1) 0) z₀ := by
    have h3 : HasDerivAt (fun w => Z.s 0 c (φ.symm (coordFin1.symm w)))
        ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).comp
          ((fderiv ℂ G (φ x₀)).comp (coordFin1.symm : ℂ →L[ℂ] (Fin 1 → ℂ))) 1) z₀ :=
      h2.hasDerivAt
    refine h3.congr_deriv ?_
    simp
    rfl
  have hσ' : deriv (fun w => Z.s 0 c (φ.symm (coordFin1.symm w))) z₀ ≠ 0 := by
    rw [hσd.deriv]
    have : sJac X.A Z.s c x₀ = fderiv ℂ G (φ x₀) (fun _ => 1) 0 := by
      rw [sJac, det_fin_one]
      rfl
    rw [← this]
    exact hnd
  have hvan : ∀ k < m, iteratedDeriv k (fun w => F c (φ.symm (coordFin1.symm w))) z₀ = 0 := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have h1 := coordFin1.symm.iteratedFDerivWithin_comp_right (F c ∘ φ.symm) uniqueDiffOn_univ
      (Set.mem_univ (coordFin1.symm z₀)) k
    rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h1
    have h4 : (fun w => F c (φ.symm (coordFin1.symm w))) = (F c ∘ φ.symm) ∘ coordFin1.symm := rfl
    rw [h4, h1, hz₀, hfil' k hk]
    simp
  obtain ⟨Q, hQ, hfeq, hσne⟩ := local_quot hfa hσa hσ0 hσ' hvan
  have hψ : Tendsto (fun x => coordFin1 (φ x)) (𝓝 x₀) (𝓝 z₀) :=
    (coordFin1.continuous.continuousAt.comp (φ.continuousAt hx₀c)).tendsto
  refine ⟨Q, hQ, ?_, ?_⟩
  · filter_upwards [hψ.eventually hfeq, φ.open_source.mem_nhds hx₀c] with x h1 h2
    have h5 : φ.symm (coordFin1.symm (coordFin1 (φ x))) = x := by
      rw [coordFin1.symm_apply_apply, φ.left_inv h2]
    simp only [h5] at h1
    exact h1
  · have hψ' : Tendsto (fun x => coordFin1 (φ x)) (𝓝[≠] x₀) (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hψ.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hx₀c), self_mem_nhdsWithin]
        with x h2 h3
      intro h4
      exact h3 (φ.injOn h2 hx₀c (coordFin1.injective h4))
    filter_upwards [hψ'.eventually hσne, nhdsWithin_le_nhds (φ.open_source.mem_nhds hx₀c)]
      with x h1 h2
    have h5 : φ.symm (coordFin1.symm (coordFin1 (φ x))) = x := by
      rw [coordFin1.symm_apply_apply, φ.left_inv h2]
    simp only [h5] at h1
    exact h1
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
