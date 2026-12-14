-- Prove2me | solution 1 for POLY.Matrix.det_mem_of_forall_sub_sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:02:19.61322+00:00
-- url     : https://prove2.me/submissions/19c3c294-f4ea-4e20-964a-5420bd237274

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Hensel lifting along a parameter

Algebraic tools for the `𝔭`-adic proof of Hilbert's irreducibility theorem
(`POLY.Irreducibility.HilbertIntegral`).

Let `O` be a commutative ring, `𝔭` a maximal ideal of `O`, `G(t, y) ∈ O[t][y]`, and `r` a simple
root of `G(t₁, y)` modulo `𝔭`. Newton's iteration in the ring `O[u]` with respect to the ideal
`(𝔭, u)` produces a polynomial `B(u)` with `G(t₁ + u, B(u)) ≡ 0` modulo `(𝔭, u)^K`. For
`q ∈ 𝔭` and `s ∈ O` the root `μ` of `G(t₁ + q s, y)` with `μ ≡ r (mod 𝔭)` is therefore congruent
modulo `𝔭^K` to `B(q s) ≡ ∑_{k < K} b_k q^k s^k`, a polynomial of degree less than `K` in `s`.
A matrix whose last column is congruent modulo an ideal to a combination of the other columns
has its determinant in that ideal.

## Main results

* `POLY.Polynomial.exists_sub_mem_and_eval_mem_pow`: Newton's iteration modulo powers of an
  ideal.
* `POLY.Polynomial.sub_mem_pow_of_eval_mem_pow`: uniqueness of a simple root modulo `𝔭^n`.
* `POLY.Polynomial.exists_forall_eval_mem_pow`: Newton's iteration along a parameter.
* `POLY.Polynomial.exists_forall_sub_sum_mem_pow`: the roots of `G(t₁ + q s, y)` in the residue
  class of a simple root of `G(t₁, y)` modulo `𝔭` are congruent modulo `𝔭^K` to the values of a
  polynomial of degree less than `K` in `s`.
* `POLY.Matrix.det_mem_of_forall_sub_sum_mem`: the determinant criterion.
-/


open Polynomial
open scoped Matrix

namespace POLY

namespace Polynomial















end Polynomial

namespace Matrix

/-- **The determinant criterion.** If the last column of a square matrix is congruent modulo an
ideal `I` to a linear combination of the other columns, then its determinant lies in `I`. -/
theorem _root_.solution {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ}
    (M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) A) (c : Fin n → A)
    (h : ∀ i, M i (Fin.last n) - ∑ j, c j * M i j.castSucc ∈ I) : M.det ∈ I := by
  set π := Ideal.Quotient.mk I
  set M' := M.map π
  set v : Fin (n + 1) → A ⧸ I := Fin.snoc (fun j ↦ π (c j)) (-1)
  have hv : M' *ᵥ v = 0 := by
    funext i
    have := Ideal.Quotient.eq_zero_iff_mem.2 (h i)
    simp only [map_sub, map_sum, map_mul] at this
    simp only [M', v, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, _root_.Matrix.map_apply, Pi.zero_apply]
    rw [← neg_eq_zero, ← this]
    simp only [mul_comm]
    ring
  have hdet : M'.det • v = 0 := by
    rw [← _root_.Matrix.one_mulVec v, ← _root_.Matrix.smul_mulVec, ← _root_.Matrix.adjugate_mul,
      ← _root_.Matrix.mulVec_mulVec, hv, _root_.Matrix.mulVec_zero]
  have := congrFun hdet (Fin.last n)
  simp only [v, Pi.smul_apply, Fin.snoc_last, smul_eq_mul, mul_neg, mul_one, neg_eq_zero,
    Pi.zero_apply] at this
  rw [show M'.det = π M.det from (RingHom.map_det π M).symm] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end Matrix

end POLY

end
