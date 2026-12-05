-- Prove2me | solution 1 for WeilConjectures.Etale.exists_lift_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:03.127506+00:00
-- url     : https://prove2.me/submissions/c5a35d8f-99db-403e-948a-7cf7bfd2ea9f

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_lift_polynomial`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section Lift

variable {A : Type u} [CommRing A] {Ω : Type v} [Field Ω] [Algebra A Ω]

set_option backward.isDefEq.respectTransparency false in

/-- Lifting a separable polynomial from a residue field -/
theorem _root_.solution (P : Ideal A) [P.IsPrime]
    (ι : P.ResidueField →+* Ω) (hι : ∀ a, ι (algebraMap A _ a) = algebraMap A Ω a)
    (h : P.ResidueField[X]) (hs : h.Separable) :
    ∃ F : A[X], algebraMap A Ω F.leadingCoeff ≠ 0 ∧
      ∀ γ : Ω, eval γ (h.map ι) = 0 → aeval γ F = 0 ∧ aeval γ (derivative F) ≠ 0 := by
  obtain ⟨b, hb, hbF⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (A ⧸ P)) h
  set F₀ := IsLocalization.integerNormalization (nonZeroDivisors (A ⧸ P)) h
  obtain ⟨F, hF, hFdeg⟩ := exists_natDegree_eq_of_mem_lifts
    (mem_lifts_of_surjective Ideal.Quotient.mk_surjective (f := Ideal.Quotient.mk P) F₀)

  let j : A ⧸ P →+* Ω := ι.comp (algebraMap (A ⧸ P) P.ResidueField)
  have hjinj : Function.Injective j :=
    ι.injective.comp (IsFractionRing.injective (A ⧸ P) P.ResidueField)
  have hj : ∀ a : A, j (Ideal.Quotient.mk P a) = algebraMap A Ω a := fun a ↦ by
    simp only [j, RingHom.comp_apply]
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply, hι]
  have hjb : j b ≠ 0 := by
    simp only [j, RingHom.comp_apply]
    exact (map_ne_zero ι).2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
  have hhb : F₀.map (algebraMap (A ⧸ P) P.ResidueField) = C (algebraMap _ _ b) * h := by
    rw [hbF]
    change b • h = _
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  have hFΩ : F.map (algebraMap A Ω) = C (j b) * h.map ι := by
    have : F.map (algebraMap A Ω) = F₀.map j := by
      rw [← hF, Polynomial.map_map]
      congr 1
      ext a
      exact (hj a).symm
    rw [this, show j = ι.comp (algebraMap (A ⧸ P) P.ResidueField) from rfl, ← Polynomial.map_map,
      hhb, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hh0 : h ≠ 0 := hs.ne_zero
  have hF₀ : F₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hhb
    have hb' : algebraMap (A ⧸ P) P.ResidueField b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    exact mul_ne_zero (by simpa using hb') hh0 hhb.symm
  refine ⟨F, ?_, fun γ hγ ↦ ⟨?_, ?_⟩⟩
  · have hlc : Ideal.Quotient.mk P F.leadingCoeff = F₀.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, ← hFdeg, ← hF, coeff_map]
    rw [← hj, hlc]
    exact (map_ne_zero_iff _ hjinj).2 (leadingCoeff_ne_zero.2 hF₀)
  · rw [aeval_def, eval₂_eq_eval_map, hFΩ, eval_mul, eval_C, hγ, mul_zero]
  · rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hFΩ, derivative_mul, derivative_C,
      zero_mul, zero_add, eval_mul, eval_C]
    refine mul_ne_zero hjb ?_
    have hsΩ : (h.map ι).Separable := hs.map
    have := hsΩ.aeval_derivative_ne_zero (x := γ) (by
      rwa [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id])
    rwa [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id] at this

end Lift

section RatPt

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra.Etale B C]

end RatPt

end WeilConjectures.Etale

end
