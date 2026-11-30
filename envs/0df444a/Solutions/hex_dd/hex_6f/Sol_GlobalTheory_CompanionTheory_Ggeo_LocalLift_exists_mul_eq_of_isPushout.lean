-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_mul_eq_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:09:13.967869+00:00
-- url     : https://prove2.me/submissions/f8c7c09c-ec26-4393-bb33-5542747dd831

import Mathlib
import Definitions.hex_27.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.LocalLift
namespace GlobalTheory.CompanionTheory.Ggeo.LocalLift
theorem _root_.solution {A B C D : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D}
    {k : C ⟶ D} (po : IsPushout f g h k) (M : Submonoid A)
    (hg : ∀ c : C, ∃ a, ∃ m ∈ M, c * g.hom m = g.hom a) (d : D) :
    ∃ m ∈ M, ∃ b, d * h.hom (f.hom m) = h.hom b := by
  have GlobalTheory.CompanionTheory.Ar.Conj.hw : ∀ a, h.hom (f.hom a) = k.hom (g.hom a) := fun a => by
    have := congrArg (fun φ : A ⟶ D => φ.hom a) po.w
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using this
  have GlobalTheory.CompanionTheory.RedCov.Levi.hd : d ∈ Subring.closure
      (Set.range (ConcreteCategory.hom h) ∪ Set.range (ConcreteCategory.hom k)) := by
    rw [CommRingCat.closure_range_union_range_eq_top_of_isPushout po]
    exact Subring.mem_top d
  refine Subring.closure_induction
    (p := fun x _ => ∃ m ∈ M, ∃ b, x * h.hom (f.hom m) = h.hom b) ?_ ?_ ?_ ?_ ?_ ?_ GlobalTheory.CompanionTheory.RedCov.Levi.hd
  · rintro x (⟨b, rfl⟩ | ⟨c, rfl⟩)
    · refine ⟨1, M.one_mem, b, ?_⟩
      show h.hom b * h.hom (f.hom 1) = h.hom b
      simp
    · show ∃ m ∈ M, ∃ b, k.hom c * h.hom (f.hom m) = h.hom b
      obtain ⟨a, m, hm, hca⟩ := hg c
      refine ⟨m, hm, f.hom a, ?_⟩
      rw [GlobalTheory.CompanionTheory.Ar.Conj.hw, GlobalTheory.CompanionTheory.Ar.Conj.hw, ← map_mul, hca]
  · exact ⟨1, M.one_mem, 0, by simp⟩
  · exact ⟨1, M.one_mem, 1, by simp⟩
  · intro x y _ _ hx hy
    obtain ⟨m₁, hm₁, b₁, e₁⟩ := hx
    obtain ⟨m₂, hm₂, b₂, e₂⟩ := hy
    refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, b₁ * f.hom m₂ + b₂ * f.hom m₁, ?_⟩
    simp only [map_mul, map_add]
    linear_combination h.hom (f.hom m₂) * e₁ + h.hom (f.hom m₁) * e₂
  · intro x _ hx
    obtain ⟨m, hm, b, e⟩ := hx
    exact ⟨m, hm, -b, by rw [neg_mul, e, map_neg]⟩
  · intro x y _ _ hx hy
    obtain ⟨m₁, hm₁, b₁, e₁⟩ := hx
    obtain ⟨m₂, hm₂, b₂, e₂⟩ := hy
    refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, b₁ * b₂, ?_⟩
    simp only [map_mul]
    linear_combination (y * h.hom (f.hom m₂)) * e₁ + h.hom b₁ * e₂
end GlobalTheory.CompanionTheory.Ggeo.LocalLift
