-- Prove2me | solution 1 for GlobalTheory.HeckeIso.graph_of_spherical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:09:51.756374+00:00
-- url     : https://prove2.me/submissions/f769ceb1-234b-4e4f-83f4-4b9f6cd78285

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_HeckeIso_rho_mul
import Theorems.hex_e7.hex_0d.Thm_GlobalTheory_HeckeIso_kill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}
namespace GlobalTheory.HeckeIso
theorem _root_.solution {A B K : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hd : ∀ g, ∃ x ∈ A, ∃ y ∈ B, g = x * y) (hK : K ≤ A) {P : Module.End ℂ V} (hP : IsAvg ρ K P)
    {S₁ S₂ : Submodule ℂ V} (h₁ : Irr ρ S₁) (h₂ : Irr ρ S₂) {f₁ f₂ : V} (hf₁ : f₁ ∈ S₁) (hf₂ : f₂ ∈ S₂)
    (n₁ : f₁ ≠ 0) (n₂ : f₂ ≠ 0) (k₁ : ∀ k ∈ K, ρ k f₁ = f₁) (k₂ : ∀ k ∈ K, ρ k f₂ = f₂)
    (hχ : ∀ x ∈ A, ∃ c : ℂ, P (ρ x f₁) = c • f₁ ∧ P (ρ x f₂) = c • f₂) : ∃ X, IsGraph ρ A S₁ S₂ X := by
  let X : Submodule ℂ (V × V) := Submodule.span ℂ {z | ∃ x ∈ A, z = (ρ x f₁, ρ x f₂)}
  have hst : ∀ x ∈ A, ∀ z ∈ X, (ρ x z.1, ρ x z.2) ∈ X := by
    intro x hx z hz
    have : X ≤ X.comap ((ρ x).prodMap (ρ x)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      exact Submodule.subset_span ⟨x * y, A.mul_mem hx hy, by simp [rho_mul]⟩
    exact this hz
  have hmem : ∀ z ∈ X, z.1 ∈ S₁ ∧ z.2 ∈ S₂ := by
    have : X ≤ S₁.prod S₂ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, -, rfl⟩
      exact ⟨h₁.stab y _ hf₁, h₂.stab y _ hf₂⟩
    exact fun z hz => this hz
  have hPX : ∀ z ∈ X, ∃ c : ℂ, P z.1 = c • f₁ ∧ P z.2 = c • f₂ := by
    have : X ≤ (Submodule.span ℂ {(f₁, f₂)}).comap (P.prodMap P) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨c, e1, e2⟩ := hχ y hy
      exact Submodule.mem_span_singleton.2 ⟨c, by simp [e1, e2]⟩
    intro z hz
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 (this hz)
    exact ⟨c, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
  have hPB : ∀ y ∈ B, ∀ s, P (ρ y s) = ρ y (P s) := fun y hy s =>
    hP.comm (ρ y) (fun k hk x => by rw [← rho_mul, ← hc k (hK hk) y hy, rho_mul]) s
  refine ⟨X, ?_, hmem, hst, fun u hu => ?_, fun u hu => ?_⟩
  · refine (Submodule.ne_bot_iff _).2 ⟨(f₁, f₂), Submodule.subset_span ⟨1, A.one_mem, by simp⟩, fun e => n₁ ?_⟩
    exact congrArg Prod.fst e
  · by_contra hu0
    have := kill hc hd h₂ P hPB (X.comap (LinearMap.inr ℂ V V)) (fun t ht => (hmem _ ht).2)
      ((Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩) (fun x hx t ht => by simpa using hst x hx _ ht)
      (fun t ht => by
        obtain ⟨c, e1, e2⟩ := hPX _ ht
        have hc0 : c = 0 := by simpa [n₁] using e1.symm
        simpa [hc0] using e2) f₂ hf₂
    exact n₂ ((hP.self _ k₂).symm.trans this)
  · by_contra hu0
    have := kill hc hd h₁ P hPB (X.comap (LinearMap.inl ℂ V V)) (fun t ht => (hmem _ ht).1)
      ((Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩) (fun x hx t ht => by simpa using hst x hx _ ht)
      (fun t ht => by
        obtain ⟨c, e1, e2⟩ := hPX _ ht
        have hc0 : c = 0 := by simpa [n₂] using e2.symm
        simpa [hc0] using e1) f₁ hf₁
    exact n₁ ((hP.self _ k₁).symm.trans this)
end GlobalTheory.HeckeIso
