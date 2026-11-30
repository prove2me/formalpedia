-- Prove2me | solution 1 for GlobalTheory.CommDet.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:57:31.594837+00:00
-- url     : https://prove2.me/submissions/70f929eb-038c-4d1b-a364-f34297745b66

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
import Theorems.hex_13.hex_0a.Thm_GlobalTheory_CommDet_drop_ne
import Theorems.hex_44.hex_fb.Thm_GlobalTheory_CommDet_map_le_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
namespace GlobalTheory.CommDet
theorem _root_.solution (C : ι → Subalgebra ℂ (Module.End ℂ V)) (v : ι) {U₁ U₂ : Submodule ℂ V}
    {c₀ : Module.End ℂ V} (hc₀ : c₀ ∈ C v)
    (hS₁ : Stab C U₁) (hS₂ : Stab C U₂) (hC₁ : Comm C U₁) (hC₂ : Comm C U₂)
    (hI₁ : Irr C U₁) (hI₂ : Irr C U₂) (hk₁ : ¬ Kills c₀ U₁) (hk₂ : ¬ Kills c₀ U₂)
    (hsc : ∀ a ∈ C v, ∃ μ : ℂ, (∀ x ∈ U₁, c₀ (a (c₀ x)) = μ • c₀ x) ∧
      (∀ x ∈ U₂, c₀ (a (c₀ x)) = μ • c₀ x))
    {X' : Submodule ℂ (V × V)} (hX' : Graph (drop C v) (U₁.map c₀) (U₂.map c₀) X') :
    ∃ X, Graph C U₁ U₂ X := by
  obtain ⟨hX'0, hX'U, hX'S, hX'l, hX'r⟩ := hX'
  set S : Set (V × V) := {z | ∃ a ∈ C v, ∃ z' ∈ X', (a z'.1, a z'.2) = z} with hSdef
  have hsub : X' ≤ Submodule.span ℂ S := fun z hz =>
    Submodule.subset_span ⟨1, one_mem _, z, hz, by simp⟩
  have hU : Submodule.span ℂ S ≤ U₁.prod U₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, z', hz', rfl⟩
    obtain ⟨h1, h2⟩ := hX'U z' hz'
    exact ⟨hS₁ v a ha _ (map_le_self hS₁ hc₀ h1), hS₂ v a ha _ (map_le_self hS₂ hc₀ h2)⟩
  have hst : ∀ w, ∀ c ∈ C w, ∀ z ∈ Submodule.span ℂ S, (c z.1, c z.2) ∈ Submodule.span ℂ S := by
    intro w c hc z hz
    have key : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap (c.prodMap c) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, z', hz', rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.prodMap_apply]
      by_cases h : w = v
      · rw [h] at hc
        exact Submodule.subset_span ⟨c * a, mul_mem hc ha, z', hz', rfl⟩
      · obtain ⟨h1, h2⟩ := hX'U z' hz'
        have hc' : c ∈ drop C v w := by rw [drop_ne C v h]; exact hc
        rw [hC₁ w v h c hc a ha _ (map_le_self hS₁ hc₀ h1),
          hC₂ w v h c hc a ha _ (map_le_self hS₂ hc₀ h2)]
        exact Submodule.subset_span ⟨a, ha, (c z'.1, c z'.2), hX'S w c hc' z' hz', rfl⟩
    have := key hz
    rwa [Submodule.mem_comap, LinearMap.prodMap_apply] at this
  have hc₀X : ∀ z ∈ Submodule.span ℂ S, (c₀ z.1, c₀ z.2) ∈ X' := by
    intro z hz
    have key : Submodule.span ℂ S ≤ X'.comap (c₀.prodMap c₀) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, z', hz', rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.prodMap_apply]
      obtain ⟨h1, h2⟩ := hX'U z' hz'
      obtain ⟨x₁, hx₁, e₁⟩ := Submodule.mem_map.mp h1
      obtain ⟨x₂, hx₂, e₂⟩ := Submodule.mem_map.mp h2
      obtain ⟨μ, hμ₁, hμ₂⟩ := hsc a ha
      have e : (c₀ (a z'.1), c₀ (a z'.2)) = μ • z' := by
        ext
        · simp only [Prod.smul_fst]
          rw [← e₁, hμ₁ x₁ hx₁]
        · simp only [Prod.smul_snd]
          rw [← e₂, hμ₂ x₂ hx₂]
      rw [e]
      exact X'.smul_mem μ hz'
    have := key hz
    rwa [Submodule.mem_comap, LinearMap.prodMap_apply] at this
  refine ⟨Submodule.span ℂ S, ?_, fun z hz => Submodule.mem_prod.mp (hU hz), hst, ?_, ?_⟩
  · intro h
    apply hX'0
    rw [eq_bot_iff, ← h]
    exact hsub
  · set K := (Submodule.span ℂ S).comap (LinearMap.inr ℂ V V) with hK
    have hKU : K ≤ U₂ := fun u hu => (Submodule.mem_prod.mp (hU hu)).2
    have hKS : Stab C K := by
      intro w c hc u hu
      have h0 := hst w c hc _ hu
      simp only [LinearMap.inr_apply, map_zero] at h0
      simpa [hK] using h0
    rcases hI₂ K hKU hKS with h | h
    · intro u hu
      have hu' : u ∈ K := by simpa [hK] using hu
      rw [h] at hu'
      exact (Submodule.mem_bot ℂ).mp hu'
    · exfalso
      apply hk₂
      intro u hu
      rw [← h] at hu
      have h0 := hc₀X _ hu
      simp only [LinearMap.inr_apply, map_zero] at h0
      exact hX'l _ h0
  · set K := (Submodule.span ℂ S).comap (LinearMap.inl ℂ V V) with hK
    have hKU : K ≤ U₁ := fun u hu => (Submodule.mem_prod.mp (hU hu)).1
    have hKS : Stab C K := by
      intro w c hc u hu
      have h0 := hst w c hc _ hu
      simp only [LinearMap.inl_apply, map_zero] at h0
      simpa [hK] using h0
    rcases hI₁ K hKU hKS with h | h
    · intro u hu
      have hu' : u ∈ K := by simpa [hK] using hu
      rw [h] at hu'
      exact (Submodule.mem_bot ℂ).mp hu'
    · exfalso
      apply hk₁
      intro u hu
      rw [← h] at hu
      have h0 := hc₀X _ hu
      simp only [LinearMap.inl_apply, map_zero] at h0
      exact hX'r _ h0
end GlobalTheory.CommDet
