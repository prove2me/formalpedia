-- Prove2me | solution 1 for WeilConjectures.Etale.exists_kummer_field
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:15.676435+00:00
-- url     : https://prove2.me/submissions/6d7192e4-cc32-48b7-b71d-db8500c0d83c

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_kummer_field`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace WeilConjectures.Etale

/-- Adjoining n-th roots gives a finite separable extension -/
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] (F : Type) [Field F]
    [Algebra A F] [IsFractionRing A F] {κ : Type} [Finite κ] (a : κ → A) (ha : ∀ k, a k ≠ 0)
    (n : ℕ) (hn0 : n ≠ 0) (hn : IsUnit (n : A)) :
    ∃ (F₂ : Type) (_ : Field F₂) (_ : Algebra F F₂) (_ : Algebra A F₂)
      (_ : IsScalarTower A F F₂), FiniteDimensional F F₂ ∧ Algebra.IsSeparable F F₂ ∧
      ∃ w : κ → F₂, (∀ k, w k ^ n = algebraMap A F₂ (a k)) ∧
        Algebra.adjoin F (Set.range w) = ⊤ := by
  classical
  set Ω := AlgebraicClosure F
  have hnF : (n : F) ≠ 0 := by
    have := hn.map (algebraMap A F)
    rw [map_natCast] at this
    exact this.ne_zero
  have haF : ∀ k, algebraMap A F (a k) ≠ 0 := fun k h ↦ ha k
    (IsFractionRing.injective A F (h.trans (map_zero _).symm))
  have hdeg : ∀ k, (X ^ n - C (algebraMap A F (a k))).degree ≠ 0 := fun k ↦ by
    rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hn0)]
    exact_mod_cast hn0
  have hroot : ∀ k, ∃ r : Ω, aeval r (X ^ n - C (algebraMap A F (a k))) = 0 := fun k ↦ by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero Ω _ (hdeg k)
    exact ⟨r, hr⟩
  choose r hr using hroot
  have hrn : ∀ k, r k ^ n = algebraMap F Ω (algebraMap A F (a k)) := fun k ↦ by
    have := hr k
    rwa [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at this
  have hint : ∀ k, IsIntegral F (r k) := fun k ↦
    ⟨X ^ n - C (algebraMap A F (a k)), monic_X_pow_sub_C _ hn0, by rw [← aeval_def]; exact hr k⟩
  have hsep : ∀ k, IsSeparable F (r k) := fun k ↦
    (separable_X_pow_sub_C _ hnF (haF k)).of_dvd (minpoly.dvd F (r k) (hr k))
  set K₂ := IntermediateField.adjoin F (Set.range r)
  letI : Algebra A K₂ := ((algebraMap F K₂).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F K₂ := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Finite (Set.range r) := Set.finite_range r |>.to_subtype
  have hfin : FiniteDimensional F K₂ :=
    IntermediateField.finiteDimensional_adjoin fun x ⟨k, hk⟩ ↦ hk ▸ hint k
  have hsepK : Algebra.IsSeparable F K₂ :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable F Ω).mpr fun x ⟨k, hk⟩ ↦ hk ▸ hsep k
  let w : κ → K₂ := fun k ↦ ⟨r k, IntermediateField.subset_adjoin F _ ⟨k, rfl⟩⟩
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, hfin, hsepK, w,
    fun k ↦ Subtype.ext ?_, ?_⟩
  · change r k ^ n = algebraMap F Ω (algebraMap A F (a k))
    exact hrn k
  · apply Subalgebra.map_injective (f := (IntermediateField.val K₂))
      (IntermediateField.val K₂).injective
    rw [AlgHom.map_adjoin, Algebra.map_top]
    have h1 : (IntermediateField.val K₂) '' Set.range w = Set.range r := by
      ext x
      simp [w]
    rw [h1]
    change Algebra.adjoin F (Set.range r) = (IntermediateField.val K₂).range
    rw [IntermediateField.range_val,
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (S := Set.range r)
        fun x (hx : x ∈ Set.range r) ↦ by obtain ⟨k, rfl⟩ := hx; exact (hint k).isAlgebraic]

end WeilConjectures.Etale
end

end
