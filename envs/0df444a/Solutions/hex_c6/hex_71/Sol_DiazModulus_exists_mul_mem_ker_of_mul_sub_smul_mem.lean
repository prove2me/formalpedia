-- Prove2me | solution 1 for DiazModulus.exists_mul_mem_ker_of_mul_sub_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:35:09.911516+00:00
-- url     : https://prove2.me/submissions/6c220df3-a3f1-4c39-95d5-18dccb7cf340

import Mathlib

open Polynomial

namespace DiazModulus

/-- Lemma K: `I = ker ε` satisfies `I·a ⊆ I` (lying over a maximal ideal of `A`). -/
theorem exists_mul_mem_ker_of_mul_sub_smul_mem {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (M : Subalgebra k A) (ε : M →ₐ[k] k) (a : A)
    (hε : ∀ x : M, (x : A) * a - ε x • a ∈ M) :
    ∀ x : M, ε x = 0 → ∃ y : M, (y : A) = x * a ∧ ε y = 0 := by
  intro x hx
  have hy : (x : A) * a ∈ M := by
    have := hε x
    rwa [hx, zero_smul, sub_zero] at this
  refine ⟨⟨_, hy⟩, rfl, ?_⟩
  haveI : Module.Finite M A := Module.Finite.of_restrictScalars_finite k M A
  haveI : Algebra.IsIntegral M A := Algebra.IsIntegral.of_finite M A
  let P : Ideal M := RingHom.ker (ε : M →+* k)
  have hsurj : Function.Surjective (ε : M →+* k) := fun c =>
    ⟨algebraMap k M c, by simp⟩
  haveI hP : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  have hker : RingHom.ker (algebraMap M A) ≤ P := by
    intro z hz
    rw [RingHom.mem_ker] at hz
    have : z = 0 := Subtype.ext hz
    rw [this]; exact P.zero_mem
  obtain ⟨Q, -, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hker
  have hxQ : (x : A) ∈ Q := by
    have : x ∈ Q.comap (algebraMap M A) := by
      rw [hQ]; exact (RingHom.mem_ker).2 hx
    exact this
  have hxaQ : (x : A) * a ∈ Q := Q.mul_mem_right a hxQ
  have : (⟨_, hy⟩ : M) ∈ Q.comap (algebraMap M A) := hxaQ
  rw [hQ] at this
  exact (RingHom.mem_ker).1 this

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (M : Subalgebra k A) (ε : M →ₐ[k] k) (a : A)
    (hε : ∀ x : M, (x : A) * a - ε x • a ∈ M) :
    ∀ x : M, ε x = 0 → ∃ y : M, (y : A) = x * a ∧ ε y = 0 :=
  DiazModulus.exists_mul_mem_ker_of_mul_sub_smul_mem M ε a hε
