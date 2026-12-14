-- Prove2me | Theorems.hex_3e.hex_a0.Thm_POLY_Polynomial_irreducible_map_of_forall_not_isRoot
-- name    : POLY.Polynomial.irreducible_map_of_forall_not_isRoot
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:20:43.487892+00:00
-- url     : https://prove2.me/theorems/3ea0860e-b23d-5496-9fa3-e489880b5afe
-- title:
--   Irreducibility after specialization from a root-free resolvent
-- statement:
--   Let F∈A[X] be monic of nonzero natural degree over a domain A with an injective map into an extension field E where F splits. Suppose R∈A[X] maps to the subset-product resolvent of the roots of F at a natural c. For a ring map φ:A→L to a field, if R mapped by φ has no root in L, then F mapped by φ is irreducible.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertResolvent.lean#L267-L311

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Theorems.hex_22.hex_a0.Thm_POLY_Polynomial_exists_ringHom_comp_algebraMap_eq

set_option autoImplicit false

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















section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]







end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]





/-- **Specialization.** Let `F` be monic of positive degree over a domain `A`, split in `E ⊇ A`,
and let `R` map to the subset-product resolvent at `c` of its roots. If the specialization of
`R` under `φ : A →+* L` has no root in the field `L`, then the specialization of `F` is
irreducible. -/
theorem irreducible_map_of_forall_not_isRoot [IsDomain A] {F : A[X]} (hF : F.Monic)
    (hn : F.natDegree ≠ 0) (hsplit : (F.map (algebraMap A E)).Splits)
    (hinj : Function.Injective (algebraMap A E)) {c : ℕ} {R : A[X]}
    (hR : R.map (algebraMap A E) =
      subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots)
    {L : Type*} [Field L] (φ : A →+* L) (h : ∀ z, ¬ (R.map φ).IsRoot z) :
    Irreducible (F.map φ) := by sorry

end Integral











end POLY.Polynomial
