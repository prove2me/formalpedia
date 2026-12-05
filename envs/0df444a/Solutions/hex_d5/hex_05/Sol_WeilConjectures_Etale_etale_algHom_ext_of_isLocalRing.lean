-- Prove2me | solution 1 for WeilConjectures.Etale.etale_algHom_ext_of_isLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:28.575244+00:00
-- url     : https://prove2.me/submissions/a3cbbbee-b7b7-440d-9308-bf3ec0d8b80b

import Mathlib
import Theorems.hex_5d.hex_7b.Thm_WeilConjectures_Etale_standardEtale_algHom_ext_of_isLocalRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_algHom_ext_of_isLocalRing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open WeilConjectures.Etale

universe u

private theorem exists_standardEtale_away {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] (Q : Ideal A) [Q.IsPrime] :
    ∃ f : A, f ∉ Q ∧ Nonempty (StandardEtalePresentation R (Localization.Away f)) := by
  have : Algebra.IsEtaleAt R Q := Algebra.FormallyEtale.comp R A (Localization.AtPrime Q)
  obtain ⟨f, hf, h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  exact ⟨f, hf, h.nonempty_standardEtalePresentation⟩

/-- Morphisms from an étale algebra to a local ring agreeing modulo the maximal ideal are equal -/
theorem _root_.solution
    {R A T Ω : Type*} [CommRing R] [CommRing A] [CommRing T] [IsLocalRing T] [Field Ω]
    [Algebra R A] [Algebra.Etale R A] [Algebra R T]
    (φ : T →+* Ω) (hφ : ∀ x, φ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal T)
    {χ₁ χ₂ : A →ₐ[R] T} (h : ∀ a, φ (χ₁ a) = φ (χ₂ a)) : χ₁ = χ₂ := by
  let Q : Ideal A := RingHom.ker (φ.comp χ₁.toRingHom)
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hfQ, ⟨P⟩⟩ := exists_standardEtale_away (R := R) Q
  have hunit (χ : A →ₐ[R] T) (hχ : φ (χ f) ≠ 0) : IsUnit (χ f) := by
    by_contra hn
    exact hχ ((hφ _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
  have h₁ : φ (χ₁ f) ≠ 0 := fun h0 ↦ hfQ (by simpa [Q] using h0)
  have h₂ : φ (χ₂ f) ≠ 0 := by rw [← h]; exact h₁
  have hu (χ : A →ₐ[R] T) (hχ : φ (χ f) ≠ 0) :
      ∀ y : Submonoid.powers f, IsUnit (χ y) := by
    rintro ⟨_, n, rfl⟩
    simpa using (hunit χ hχ).pow n
  let L (χ : A →ₐ[R] T) (hχ : φ (χ f) ≠ 0) : Localization.Away f →ₐ[R] T :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) (hu χ hχ)
  have hL (χ : A →ₐ[R] T) (hχ : φ (χ f) ≠ 0) (a : A) :
      L χ hχ (algebraMap A (Localization.Away f) a) = χ a :=
    IsLocalization.lift_eq _ a
  have hφL : φ.comp (L χ₁ h₁).toRingHom = φ.comp (L χ₂ h₂).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hL, h]
  have hPL : (L χ₁ h₁).comp P.equivRing.symm.toAlgHom = (L χ₂ h₂).comp P.equivRing.symm.toAlgHom :=
    WeilConjectures.Etale.standardEtale_algHom_ext_of_isLocalRing φ hφ P.P
      (congrArg (fun ψ : Localization.Away f →+* Ω ↦ ψ (P.equivRing.symm P.X)) hφL)
  have hL₁₂ : L χ₁ h₁ = L χ₂ h₂ := by
    refine AlgHom.ext fun y ↦ ?_
    obtain ⟨z, rfl⟩ := P.equivRing.symm.surjective y
    exact congrArg (fun ψ : P.Ring →ₐ[R] T ↦ ψ z) hPL
  ext a
  rw [← hL χ₁ h₁ a, ← hL χ₂ h₂ a, hL₁₂]
end

end
