-- Prove2me | solution 1 for POLY.Polynomial.exists_map_eq_scaleRoots
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:56:33.250239+00:00
-- url     : https://prove2.me/submissions/34510f92-68e9-48ea-8278-db0f2502f170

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

set_option autoImplicit false


section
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

























end NumberField


namespace Polynomial

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The coefficients of a polynomial over `R[X]` have bounded degree. -/
private theorem exists_forall_natDegree_coeff_le {R : Type*} [Semiring R] (G : R[X][X]) :
    ∃ D, ∀ i, (G.coeff i).natDegree ≤ D := by
  refine ⟨(Finset.range (G.natDegree + 1)).sup fun i ↦ (G.coeff i).natDegree, fun i ↦ ?_⟩
  by_cases hi : i ≤ G.natDegree
  · exact Finset.le_sup (f := fun i ↦ (G.coeff i).natDegree)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · simp [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]





















/-- A monic polynomial over `K[t]`, `K` a number field, becomes a monic polynomial with
coefficients in `𝓞 K[t]` after scaling its roots by a nonzero element of `𝓞 K`. -/
theorem _root_.solution {R : K[X][X]} (hR : R.Monic) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∃ G : (𝓞 K)[X][X], G.Monic ∧
      G.map (mapRingHom (algebraMap (𝓞 K) K)) = R.scaleRoots (C (algebraMap (𝓞 K) K a)) := by
  obtain ⟨N, hN⟩ := exists_forall_natDegree_coeff_le R
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K))
    (Finset.range (R.natDegree + 1) ×ˢ Finset.range (N + 1))
    (fun ij : ℕ × ℕ ↦ (R.coeff ij.1).coeff ij.2) (S := K)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hint' : ∀ i j, (algebraMap (𝓞 K) K b * (R.coeff i).coeff j) ∈
      Set.range (algebraMap (𝓞 K) K) := fun i j ↦ by
    by_cases hi : i ≤ R.natDegree
    · by_cases hj : j ≤ N
      · obtain ⟨y, hy⟩ := hint (i, j) (Finset.mem_product.2
          ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), Finset.mem_range.2 (Nat.lt_succ_of_le hj)⟩)
        exact ⟨y, by rw [hy, Algebra.smul_def]⟩
      · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt ((hN i).trans_lt (not_le.1 hj))]; simp⟩
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; simp⟩
  refine ⟨b, hb0, ?_⟩
  have hlifts : R.scaleRoots (C (algebraMap (𝓞 K) K b)) ∈
      lifts (mapRingHom (algebraMap (𝓞 K) K)) := by
    refine (lifts_iff_coeff_lifts _).2 fun i ↦ ?_
    rw [coeff_scaleRoots, ← C_pow]
    refine (lifts_iff_coeff_lifts _).2 fun j ↦ ?_
    rw [coeff_mul_C]
    rcases Nat.lt_or_ge i R.natDegree with hi | hi
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
      obtain ⟨y, hy⟩ := hint' i j
      exact ⟨y * b ^ k, by rw [show R.natDegree - i = k + 1 by omega, map_mul, hy, map_pow]; ring⟩
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases hi.eq_or_lt with h | h
      · rw [← h, hR.coeff_natDegree, coeff_one]
        exact ⟨if j = 0 then 1 else 0, by split_ifs <;> simp⟩
      · rw [coeff_eq_zero_of_natDegree_lt h]
        exact ⟨0, by simp⟩
  obtain ⟨G, hG, -, hGm⟩ := lifts_and_natDegree_eq_and_monic hlifts
    ((monic_scaleRoots_iff _).2 hR)
  exact ⟨G, hGm, hG⟩



end Polynomial

end POLY

end
