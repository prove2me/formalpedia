-- Prove2me | Theorems.hex_18.hex_67.Thm_POLY_exists_degree_lt_forall_eval_eq
-- name    : POLY.exists_degree_lt_forall_eval_eq
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:40:38.429367+00:00
-- url     : https://prove2.me/theorems/18670c97-b934-54f7-a38a-d64db6c3fa98
-- title:
--   Interpolation on a finite set from congruences and norm bounds
-- statement:
--   For a number field K and ideal P of its integers, let S be a finite set of naturals below L with |S|>m. Assume values ν(s) are congruent modulo P^m to a fixed polynomial of degree less than m, their houses are bounded by M, and ((m+1)! L^(m²) M)^[K:Q] is less than (absNorm P)^m. There is a polynomial Q over K of degree less than m taking all values ν(s).
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertIntegral.lean#L394-L425

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Definitions.hex_e4.hex_8e.Def_FourCubesMinimum_POLY_Irreducibility_HilbertIntegral
import Theorems.hex_4d.hex_61.Thm_POLY_Polynomial_exists_degree_lt_eval_eq_of_det_eq_zero
import Theorems.hex_2b.hex_06.Thm_POLY_det_eq_zero_of_sub_sum_mem_pow

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/




/-!
# Hilbert's irreducibility theorem: the `𝔭`-adic argument

Let `K` be a number field with ring of integers `𝓞 K`, and let `G ∈ 𝓞 K[t][y]` be monic in `y`,
separable over `K(t)`, without a root in `K[t]`. Then some specialization `G(n, y)`, `n ∈ ℤ`, has
no root in `𝓞 K`. Together with the resolvent reduction
(`POLY.Polynomial.exists_monic_separable_resolvent`) this gives Hilbert's irreducibility theorem
for one specialization: a monic irreducible `F ∈ K[t][x]` has an irreducible specialization
`F(t₀, x)` at some integer `t₀`. The rest of Hilbert's theorem (arithmetic progressions, several
parameters and variables) is derived from this in `POLY.Irreducibility.Hilbert`.

The proof is a `𝔭`-adic variant of Dörge's argument (Prasolov, pp. 65–68). Choose `t₁ ∈ ℤ` at
which the resultant of `G` and `∂G/∂y` does not vanish, and a prime `𝔭` of large norm `q` not
dividing its value. Suppose that `G(t₁ + q s, y)` has a root `μ_s ∈ 𝓞 K` for every `s < L`.
Modulo `𝔭` the root `μ_s` is a simple root of `G(t₁, y)`; by the pigeonhole principle many `s`
share the residue class. Within a class, Hensel lifting along the parameter
(`POLY.Polynomial.exists_forall_sub_sum_mem_pow`) gives `μ_s ≡ c(s) (mod 𝔭^m)` for a polynomial
`c` of degree less than `m`. Hence for any `m + 1` points of the class the determinant `Δ` of the
matrix with rows `(1, s, …, s^(m-1), μ_s)` lies in `𝔭^m`, so its norm is divisible by `q^m`,
while the house of `Δ` is `O(q^D)` with `D` independent of `q`. For `m > [K : ℚ] D` and `q`
large this forces `Δ = 0`: all points of the class lie on one polynomial `P` of degree less than
`m`, and then `G(t, P((t - t₁)/q))` has more roots than its degree, so `P((t - t₁)/q)` is a root
of `G` in `K[t]`.

## Main results

* `POLY.house_det_le`: the house of a determinant with bounded columns.
* `POLY.house_le_of_monic_of_eval_eq_zero`: Cauchy's bound for the house of a root.
* `POLY.exists_isMaximal_notMem_lt_absNorm`: maximal ideals of large norm avoiding an element.
* `POLY.det_eq_zero_of_sub_sum_mem_pow`: the vanishing of the determinant `Δ`.
* `POLY.exists_degree_lt_forall_eval_eq`: the points of one residue class lie on one polynomial.
* `POLY.Polynomial.exists_forall_eval_ne_zero`: the root version stated above.
* `POLY.Polynomial.exists_map_eq_scaleRoots`: clearing denominators of a monic polynomial.
* `POLY.Polynomial.exists_irreducible_map_evalRingHom`: Hilbert's irreducibility theorem for one
  specialization.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.4.1, p. 65, with Dörge's proof on
  pp. 65–68 (the archimedean form of the argument: divided differences of a branch of the
  algebraic function at integer points).
* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the resolvent reduction).
-/


open Polynomial NumberField

namespace POLY

namespace Polynomial







end Polynomial

section NumberField

variable {K : Type*} [Field K] [NumberField K]























/-- **One residue class lies on one polynomial.** Let `S` be a set of more than `m` natural
numbers below `L`, and `ν_s ∈ 𝓞 K` (`s ∈ S`) with `ν_s ≡ ∑_{k < m} c_k s^k (mod 𝔭^m)` and house
at most `M`. If `((m + 1)! L^(m²) M)^[K : ℚ] < N(𝔭)^m`, then there is a polynomial `Q ∈ K[X]` of
degree less than `m` with `Q(s) = ν_s` for all `s ∈ S`. -/
theorem exists_degree_lt_forall_eval_eq {P : Ideal (𝓞 K)} {m L : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s < L) (hmS : m < S.card) (ν : ℕ → 𝓞 K) (c : ℕ → 𝓞 K)
    (hc : ∀ s ∈ S, ν s - ∑ k ∈ Finset.range m, c k * (s : 𝓞 K) ^ k ∈ P ^ m) {M : ℝ}
    (hν : ∀ s ∈ S, house (algebraMap (𝓞 K) K (ν s)) ≤ M)
    (hlt : ((m + 1).factorial * ((L : ℝ) ^ m) ^ m * M) ^ Module.finrank ℚ K <
      (Ideal.absNorm P : ℝ) ^ m) :
    ∃ Q : K[X], Q.degree < m ∧ ∀ s ∈ S, Q.eval (s : K) = algebraMap (𝓞 K) K (ν s) := by sorry

end NumberField


namespace Polynomial

open NumberField

variable {K : Type*} [Field K] [NumberField K]



























end Polynomial

end POLY
