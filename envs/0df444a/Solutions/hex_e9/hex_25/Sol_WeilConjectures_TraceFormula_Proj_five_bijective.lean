-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.five_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:25.325239+00:00
-- url     : https://prove2.me/submissions/5d6d0b44-96a1-4753-ba02-d16b759e208e

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.five_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

/-- The five lemma for abelian groups -/
theorem _root_.solution {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅] [AddCommGroup B₁] [AddCommGroup B₂]
    [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    (u₁ : A₁ →+ A₂) (u₂ : A₂ →+ A₃) (u₃ : A₃ →+ A₄) (u₄ : A₄ →+ A₅)
    (v₁ : B₁ →+ B₂) (v₂ : B₂ →+ B₃) (v₃ : B₃ →+ B₄) (v₄ : B₄ →+ B₅)
    (φ₁ : A₁ →+ B₁) (φ₂ : A₂ →+ B₂) (φ₃ : A₃ →+ B₃) (φ₄ : A₄ →+ B₄) (φ₅ : A₅ →+ B₅)
    (h₁ : ∀ a, φ₂ (u₁ a) = v₁ (φ₁ a)) (h₂ : ∀ a, φ₃ (u₂ a) = v₂ (φ₂ a))
    (h₃ : ∀ a, φ₄ (u₃ a) = v₃ (φ₃ a)) (h₄ : ∀ a, φ₅ (u₄ a) = v₄ (φ₄ a))
    (eA₂ : ∀ a, u₂ a = 0 → ∃ b, u₁ b = a) (eA₃ : ∀ a, u₃ a = 0 → ∃ b, u₂ b = a)
    (eA₄ : ∀ a, u₄ a = 0 → ∃ b, u₃ b = a) (cA₂ : ∀ a, u₂ (u₁ a) = 0) (cA₃ : ∀ a, u₃ (u₂ a) = 0)
    (eB₂ : ∀ b, v₂ b = 0 → ∃ c, v₁ c = b) (eB₃ : ∀ b, v₃ b = 0 → ∃ c, v₂ c = b)
    (eB₄ : ∀ b, v₄ b = 0 → ∃ c, v₃ c = b) (cB₃ : ∀ b, v₃ (v₂ b) = 0) (cB₄ : ∀ b, v₄ (v₃ b) = 0)
    (s₁ : Function.Surjective φ₁) (b₂ : Function.Bijective φ₂) (b₄ : Function.Bijective φ₄)
    (i₅ : Function.Injective φ₅) : Function.Bijective φ₃ := by
  refine ⟨(injective_iff_map_eq_zero φ₃).mpr fun a ha ↦ ?_, fun b ↦ ?_⟩
  ·
    have h4 : φ₄ (u₃ a) = 0 := by rw [h₃, ha, map_zero]
    obtain ⟨a₂, rfl⟩ := eA₃ a (b₄.1 (h4.trans (map_zero φ₄).symm))
    have h2 : v₂ (φ₂ a₂) = 0 := by rw [← h₂]; exact ha
    obtain ⟨c, hc⟩ := eB₂ _ h2
    obtain ⟨a₁, rfl⟩ := s₁ c
    rw [← h₁] at hc
    rw [← b₂.1 hc, cA₂]
  ·
    obtain ⟨a₄, ha₄⟩ := b₄.2 (v₃ b)
    have h5 : φ₅ (u₄ a₄) = 0 := by rw [h₄, ha₄, cB₄]
    obtain ⟨a₃, ha₃⟩ := eA₄ a₄ (i₅ (h5.trans (map_zero φ₅).symm))
    have hd : v₃ (b - φ₃ a₃) = 0 := by rw [map_sub, ← h₃, ha₃, ha₄, sub_self]
    obtain ⟨c, hc⟩ := eB₃ _ hd
    obtain ⟨a₂, rfl⟩ := b₂.2 c
    refine ⟨a₃ + u₂ a₂, ?_⟩
    rw [map_add, h₂, hc, add_sub_cancel]

section Good

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated] (V : 𝒞)

variable {Φ V}

end Good

section Bounded

open DerivedCategory

variable {𝒜 𝒟 : Type*}
  [Category* 𝒜]
  [Abelian 𝒜]
  [HasDerivedCategory 𝒜]
  [Category* 𝒟]
  [HasZeroObject 𝒟]
  [HasShift 𝒟 ℤ]
  [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒟]
  (Φ : DerivedCategory 𝒜 ⥤ 𝒟)
  [Φ.CommShift ℤ]
  [Φ.IsTriangulated]
  (V : DerivedCategory 𝒜)

end Bounded

end WeilConjectures.TraceFormula.Proj

end
