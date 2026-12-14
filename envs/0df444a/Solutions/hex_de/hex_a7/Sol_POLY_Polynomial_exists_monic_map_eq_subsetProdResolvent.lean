-- Prove2me | solution 1 for POLY.Polynomial.exists_monic_map_eq_subsetProdResolvent
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:03:13.596437+00:00
-- url     : https://prove2.me/submissions/59fc09ec-70fc-498d-aa48-bd8e8cdcf584

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/



/-!
# The resolvent reduction for Hilbert's irreducibility theorem

Let `A` be an integrally closed domain of characteristic zero with fraction field `K`, and let
`F ∈ A[x]` be monic and irreducible over `K`, of degree `n`, with roots `α₁, …, α_n` in a
splitting field `E`. For an integer `c`, the **subset-product resolvent**
`R(y) = ∏_S (y - ∏_{i ∈ S} (c - α_i))`, the product over the proper nonempty sub-multisets `S`
of the roots, has coefficients in `A`. For a suitable `c` the values `∏_{i ∈ S} (c - α_i)` are
pairwise distinct, and then `R` has no root in `K`: a root would be fixed by the Galois group,
so the factor `∏_{i ∈ S} (x - α_i)` of `F` would have coefficients in `K`. Conversely, if a
specialization `F_φ` of `F` under a ring homomorphism `φ : A →+* L` to a field factors with a
monic factor `G` of degree `d`, `0 < d < n`, then `G(c)` is a root of the specialization `R_φ`:
extending `φ` to the integral closure of `A` in `E` identifies the roots of `F_φ` with the
images of the `α_i`. Hence the irreducibility of `F_φ` follows from `R_φ` having no root in `L`.
This reduces Hilbert's irreducibility theorem to its statement for the absence of roots.

## Main definitions

* `POLY.Polynomial.subsetProdResolvent c n M`: the polynomial
  `∏_{0 < d < n} ∏_{S ≤ M, |S| = d} (y - ∏_{a ∈ S} (c - a))`.

## Main results

* `POLY.Polynomial.exists_ringHom_comp_algebraMap_eq`: a homomorphism from a domain to a field
  extends to an integral extension domain, with values in an algebraic closure.
* `POLY.Polynomial.irreducible_integralNormalization_iff`: over a field the integral
  normalization of a nonzero polynomial is irreducible exactly when the polynomial is.
* `POLY.Polynomial.separable_subsetProdResolvent`: the resolvent is separable when the products
  are pairwise distinct.
* `POLY.Polynomial.exists_monic_separable_resolvent` and `POLY.Polynomial.exists_monic_resolvent`:
  the resolvent reduction.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the reduction of irreducibility to the absence of zeros,
  there via Theorem 15; used in the proof of Theorem 46, p. 300).
-/


open Polynomial

namespace POLY.Polynomial

universe u v

variable {T U : Type*} [CommRing T] [CommRing U]



/-- The subset-product resolvent commutes with ring homomorphisms. -/
private theorem map_subsetProdResolvent (f : T →+* U) (c : T) (n : ℕ) (M : Multiset T) :
    (subsetProdResolvent c n M).map f = subsetProdResolvent (f c) n (M.map f) := by
  simp [subsetProdResolvent, Polynomial.map_prod, Polynomial.map_multiset_prod,
    Multiset.powersetCard_map, Multiset.map_map, map_multiset_prod]

/-- The subset-product resolvent is monic. -/
private theorem monic_subsetProdResolvent (c : T) (n : ℕ) (M : Multiset T) :
    (subsetProdResolvent c n M).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _









section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]

/-- A polynomial over a finite Galois extension `E/K` fixed by the Galois group has its
coefficients in `K`. -/
private theorem mem_lifts_of_forall_map_eq {p : E[X]} (hp : ∀ σ : Gal(E/K), p.map (σ : E →+* E) = p) :
    p ∈ lifts (algebraMap K E) := by
  refine (lifts_iff_coeff_lifts p).2 fun i ↦ ?_
  refine (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ ?_
  simpa using congrArg (·.coeff i) (hp σ)

omit [IsGalois K E] [FiniteDimensional K E] in
/-- The Galois group permutes the roots of a polynomial with coefficients in `A` that splits in
`E`. -/
private theorem map_roots_map_algebraMap_eq {F : A[X]} (hsplit : (F.map (algebraMap A E)).Splits)
    (σ : Gal(E/K)) :
    (F.map (algebraMap A E)).roots.map σ = (F.map (algebraMap A E)).roots := by
  have : (F.map (algebraMap A E)).map (σ : E →+* E) = F.map (algebraMap A E) := by
    rw [map_map]
    congr 1
    ext a
    simp [IsScalarTower.algebraMap_apply A K E]
  have h := hsplit.roots_map_of_injective (σ : E →+* E).injective
  rw [this] at h
  exact h.symm



end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]

/-- The roots in `E` of a monic polynomial over `A` lie in the integral closure of `A` in `E`. -/
private theorem exists_map_val_eq_roots {F : A[X]} (hF : F.Monic) :
    ∃ N : Multiset (integralClosure A E),
      N.map (algebraMap (integralClosure A E) E) = (F.map (algebraMap A E)).roots := by
  refine ⟨(F.map (algebraMap A E)).roots.attach.map fun a ↦ ⟨a.1, ?_⟩, ?_⟩
  · refine ⟨F, hF, ?_⟩
    have := (mem_roots'.1 a.2).2
    rwa [IsRoot, eval_map, ← aeval_def] at this
  · rw [Multiset.map_map]
    exact Multiset.attach_map_val _





end Integral

/-- For `A` integrally closed with fraction field `K` and `F` monic over `A` split in the Galois
extension `E` of `K`, the subset-product resolvent of the roots of `F` has coefficients in `A`:
they are integral over `A` and fixed by the Galois group. -/
theorem _root_.solution {A K E : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Field E] [Algebra A K] [IsFractionRing A K] [Algebra K E]
    [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E] {F : A[X]}
    (hF : F.Monic) (hsplit : (F.map (algebraMap A E)).Splits) (c : ℕ) :
    ∃ R : A[X], R.Monic ∧ R.map (algebraMap A E) =
      subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots := by
  obtain ⟨N, hN⟩ := exists_map_val_eq_roots (E := E) hF
  set P := subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots
  have hP : P = (subsetProdResolvent (c : integralClosure A E) F.natDegree N).map
      (algebraMap (integralClosure A E) E) := by
    rw [map_subsetProdResolvent, map_natCast, hN]
  have hfix : P ∈ lifts (algebraMap K E) := mem_lifts_of_forall_map_eq fun σ ↦ by
    rw [map_subsetProdResolvent, map_natCast]
    exact congrArg _ (map_roots_map_algebraMap_eq hsplit σ)
  have hlifts : P ∈ lifts (algebraMap A E) := by
    refine (lifts_iff_coeff_lifts _).2 fun i ↦ ?_
    obtain ⟨k, hk⟩ := (lifts_iff_coeff_lifts _).1 hfix i
    have hint : IsIntegral A (P.coeff i) := by
      rw [hP, coeff_map]
      exact ((subsetProdResolvent (c : integralClosure A E) F.natDegree N).coeff i).2
    rw [← hk] at hint
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
      ((isIntegral_algHom_iff (IsScalarTower.toAlgHom A K E) (algebraMap K E).injective).1 hint)
    exact ⟨a, by rw [← hk, IsScalarTower.algebraMap_apply A K E]⟩
  obtain ⟨R, hR, -, hRm⟩ := lifts_and_natDegree_eq_and_monic hlifts
    (monic_subsetProdResolvent _ _ _)
  exact ⟨R, hRm, hR⟩









end POLY.Polynomial

end
