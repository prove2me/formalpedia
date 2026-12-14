-- Prove2me | solution 1 for POLY.exists_forall_smul_ne
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:09:32.718253+00:00
-- url     : https://prove2.me/submissions/b5394934-ad41-4b84-b2dc-c1a6a9b7482a

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/


/-!
# Irreducible polynomials without roots modulo infinitely many primes

Let `K` be a number field and let `f ∈ 𝓞_K[x]` be monic, irreducible over `K` and of degree
greater than one. Then `f` has no root modulo infinitely many primes `𝔭` of `𝓞_K`: no `w ∈ 𝓞_K`
has `f(w) ∈ 𝔭`. By Jordan's lemma the Galois group of the splitting field `L` of `f`, acting
transitively on the roots, contains an element `σ` fixing no root; by the Chebotarev density
theorem `σ` is a Frobenius element at a prime `𝔔` of `𝓞_L` above infinitely many primes `𝔭`. If
`f(w) ∈ 𝔭`, then `w ≡ α (mod 𝔔)` for a root `α`, hence `w ≡ σ α (mod 𝔔)`, and `α - σ α ∈ 𝔔`;
this happens only for the finitely many `𝔭` dividing the norm of the product of the differences
of distinct roots.

## Main results

* `POLY.exists_forall_smul_ne`: **Jordan's lemma**, a finite group acting transitively on a
  finite set with more than one element contains an element without fixed points.
* `POLY.Polynomial.irreducible_scaleRoots`: scaling the roots of an irreducible polynomial over
  a field by a nonzero element preserves irreducibility.
* `POLY.Polynomial.exists_notMem_forall_eval_notMem`: an irreducible monic polynomial over
  `𝓞_K` of degree greater than one has no root modulo some prime not containing a given nonzero
  element.

The Chebotarev density theorem is TauCeti's `NumberField.Chebotarev.hia_infinite_frobeniusPrimeSet`.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 4.4 (Hilbert's irreducibility theorem over number fields, with arithmetic
  progressions), where the corresponding step uses reduction modulo primes of degree one.
* J.-P. Serre, *On a theorem of Jordan*, Bull. Amer. Math. Soc. 40 (2003), 429–440, Theorem 1.
-/

open Polynomial IsDedekindDomain
open scoped NumberField

namespace POLY

/-- **Jordan's lemma**: a finite group acting transitively on a finite set with more than one
element contains an element without fixed points. By Burnside's lemma the average number of
fixed points is the number of orbits, one, while the identity fixes more than one point. -/
theorem _root_.solution {G X : Type*} [Group G] [Finite G] [MulAction G X] [Finite X]
    [MulAction.IsPretransitive G X] (hX : 1 < Nat.card X) : ∃ g : G, ∀ x : X, g • x ≠ x := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype X := Fintype.ofFinite X
  by_contra! h
  have hsum := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hΩ : Fintype.card (Quotient (MulAction.orbitRel G X)) ≤ 1 := by
    refine Fintype.card_le_one_iff.2 fun a b ↦ ?_
    induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    exact Quotient.sound (MulAction.exists_smul_eq G y x)
  have hpos (g : G) : 1 ≤ Fintype.card (MulAction.fixedBy X g) := by
    obtain ⟨x, hx⟩ := h g
    exact Fintype.card_pos_iff.2 ⟨⟨x, hx⟩⟩
  have h1 : Fintype.card (MulAction.fixedBy X (1 : G)) = Fintype.card X := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun x ↦ by simp)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), h1] at hsum
  have := Finset.card_nsmul_le_sum (Finset.univ.erase (1 : G)) _ 1 fun g _ ↦ hpos g
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul,
    mul_one] at this
  have hG := Fintype.card_pos (α := G)
  rw [Nat.card_eq_fintype_card] at hX
  have := Nat.mul_le_mul_right (Fintype.card G) hΩ
  omega



namespace Polynomial





variable {K : Type*} [Field K] [NumberField K]



end Polynomial

end POLY

end
