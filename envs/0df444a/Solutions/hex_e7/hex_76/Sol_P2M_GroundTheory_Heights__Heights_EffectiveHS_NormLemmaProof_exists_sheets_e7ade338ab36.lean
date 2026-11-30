-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_exists_sheets_e7ade338ab36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:43:27.525878+00:00
-- url     : https://prove2.me/submissions/3b514167-f88a-4282-a713-5a4e65f48490

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX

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
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
variable {MS : Type} [TopologicalSpace MS] {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
theorem _root_.solution {z : MS → X} {B : Set X} (hB : IsOpen B) (hz : ∀ p, z p ∈ B)
    (hcov : IsCoveringMap (B.codRestrict z hz)) {x₀ : X} (hx₀ : x₀ ∈ B)
    (hfin : (z ⁻¹' {x₀}).Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (σ : ι → X → MS) (W : Set X), IsOpen W ∧ x₀ ∈ W ∧
      (∀ i, ContinuousOn (σ i) W) ∧ (∀ y ∈ W, ∀ i, z (σ i y) = y) ∧
      (∀ y ∈ W, Set.BijOn (fun i => σ i y) Set.univ (z ⁻¹' {y})) := by
  classical
  set f := B.codRestrict z hz with hf
  obtain ⟨_, U, hxU, hUo, hfU, H, hH⟩ := hcov ⟨x₀, hx₀⟩
  have hfib : (f ⁻¹' {⟨x₀, hx₀⟩} : Set MS) = z ⁻¹' {x₀} := by
    ext q; simp [f, Subtype.ext_iff]
  have : Finite (f ⁻¹' {⟨x₀, hx₀⟩}) := by rw [hfib]; exact hfin.to_subtype
  let τ : (f ⁻¹' {⟨x₀, hx₀⟩}) → B → MS := fun i b =>
    if hb : b ∈ U then ((H.symm (⟨b, hb⟩, i)) : MS) else (i : MS)
  let σ : (f ⁻¹' {⟨x₀, hx₀⟩}) → X → MS := fun i y =>
    if hy : y ∈ B then τ i ⟨y, hy⟩ else (i : MS)
  have hσ : ∀ i (b : B) (hb : b ∈ U), σ i b = ((H.symm (⟨b, hb⟩, i)) : MS) := by
    intro i b hb
    simp only [σ, τ, dif_pos b.2, Subtype.coe_eta, dif_pos hb]
  have hzH : ∀ (b : B) (hb : b ∈ U) i, z ((H.symm (⟨b, hb⟩, i)) : MS) = b := by
    intro b hb i
    have h1 := hH (H.symm (⟨b, hb⟩, i))
    rw [H.apply_symm_apply] at h1
    have h2 := congrArg Subtype.val h1
    simpa [f] using h2.symm
  refine ⟨f ⁻¹' {⟨x₀, hx₀⟩}, Fintype.ofFinite _, σ, Subtype.val '' U,
    hB.isOpenMap_subtype_val U hUo, ⟨⟨x₀, hx₀⟩, hxU, rfl⟩, ?_, ?_, ?_⟩
  · intro i
    rintro _ ⟨b, hb, rfl⟩
    have hτ : ContinuousOn (τ i) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : U.domRestrict (τ i) = fun b : U => ((H.symm (b, i)) : MS) := by
        funext b
        simp only [Set.domRestrict_apply, τ, dif_pos b.2]
      rw [he]
      exact continuous_subtype_val.comp
        (H.symm.continuous.comp (Continuous.prodMk continuous_id continuous_const))
    have hτb : ContinuousAt (τ i) b := hτ.continuousAt (hUo.mem_nhds hb)
    have hres : B.domRestrict (σ i) = τ i := by
      funext b'
      simp only [Set.domRestrict_apply, σ, dif_pos b'.2, Subtype.coe_eta]
    have hw : ContinuousWithinAt (σ i) B b := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ b.2, hres]
      exact hτb
    exact (hw.continuousAt (hB.mem_nhds b.2)).continuousWithinAt
  · rintro _ ⟨b, hb, rfl⟩ i
    rw [hσ i b hb]
    exact hzH b hb i
  · rintro _ ⟨b, hb, rfl⟩
    refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun q hq => ?_⟩
    · show z (σ i b) = b
      rw [hσ i b hb]
      exact hzH b hb i
    · simp only [hσ _ b hb] at hij
      have h1 := H.symm.injective (Subtype.ext hij)
      exact congrArg Prod.snd h1
    · have hfq : f q = b := Subtype.ext (by simpa [f] using hq)
      have hqU : q ∈ f ⁻¹' U := by
        show f q ∈ U
        rw [hfq]; exact hb
      refine ⟨(H ⟨q, hqU⟩).2, trivial, ?_⟩
      show σ _ b = q
      rw [hσ _ b hb]
      have h1 : (H ⟨q, hqU⟩).1 = ⟨b, hb⟩ := by
        apply Subtype.ext
        rw [hH]
        exact hfq
      have h2 : H.symm (⟨b, hb⟩, (H ⟨q, hqU⟩).2) = ⟨q, hqU⟩ := by
        rw [H.symm_apply_eq]
        exact Prod.ext h1.symm rfl
      rw [h2]
end GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
