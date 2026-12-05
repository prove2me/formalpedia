-- Prove2me | solution 1 for WeilConjectures.Etale.universalHomeo_specMap_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:51.645156+00:00
-- url     : https://prove2.me/submissions/e4b5d0b8-1efe-4d50-8d37-252539eb9738

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.universalHomeo_specMap_of_pow`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

namespace WeilConjectures.Etale

universe u

/-- A map onto $q$-th powers gives a universal homeomorphism -/
theorem _root_.solution {C D : CommRingCat.{u}} (β : C ⟶ D) (q : ℕ) (hq : 0 < q)
    (hinj : Function.Injective β.hom)
    (hpow : ∀ z : D, ∃ m, z ^ q ^ m ∈ β.hom.range)
    (hfrob : ∀ (L : Type u) [Field L] (_ : C →+* L) (m : ℕ),
      Function.Injective (fun x : L ↦ x ^ q ^ m)) :
    IsIntegralHom (Spec.map β) ∧ UniversallyInjective (Spec.map β) ∧ Surjective (Spec.map β) := by
  have hint : β.hom.IsIntegral := fun z ↦ by
    obtain ⟨m, c, hc⟩ := hpow z
    refine ⟨X ^ (q ^ m) - Polynomial.C c, monic_X_pow_sub_C c (pow_ne_zero _ hq.ne'), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hc, sub_self]
  refine ⟨IsIntegralHom.SpecMap_iff.2 hint, ?_, ?_⟩
  · refine ((tfae_universallyInjective (Spec.map β)).out 0 1).2 ?_
    intro K _ a b h
    dsimp only at h
    rw [← Spec.map_preimage a, ← Spec.map_preimage b, ← Spec.map_comp, ← Spec.map_comp] at h
    rw [← Spec.map_preimage a, ← Spec.map_preimage b]
    congr 1
    have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    apply CommRingCat.hom_ext
    ext x
    obtain ⟨m, r, hr⟩ := hpow x
    have hf : (Spec.preimage a).hom.comp β.hom = (Spec.preimage b).hom.comp β.hom := h'
    apply hfrob K ((Spec.preimage a).hom.comp β.hom) m
    change (Spec.preimage a).hom x ^ _ = (Spec.preimage b).hom x ^ _
    rw [← map_pow, ← map_pow, ← hr]
    exact congrArg (fun φ : C →+* K ↦ φ r) hf
  · let _ : Algebra C D := β.hom.toAlgebra
    have : Algebra.IsIntegral C D := ⟨hint⟩
    refine ⟨fun P ↦ ?_⟩
    have : P.asIdeal.IsPrime := P.isPrime
    obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := D) P.asIdeal ⊥
      (by
        intro x hx
        have : β x = 0 := hx
        rw [(injective_iff_map_eq_zero _).1 hinj x this]
        exact zero_mem _)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQP⟩

end WeilConjectures.Etale

end
