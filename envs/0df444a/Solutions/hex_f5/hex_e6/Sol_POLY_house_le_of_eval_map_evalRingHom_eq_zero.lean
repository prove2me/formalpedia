-- Prove2me | solution 1 for POLY.house_le_of_eval_map_evalRingHom_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:20:57.227963+00:00
-- url     : https://prove2.me/submissions/b8aac9c0-960f-454f-9102-13835fe98c05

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
import Theorems.hex_49.hex_7b.Thm_POLY_house_le_of_monic_of_eval_eq_zero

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

















/-- **The house of a root of a specialization.** If `G ∈ 𝓞 K[t][y]` is monic in `y` with
coefficients of degree at most `D` in `t`, then a root `μ` of `G(n, y)` has house at most
`A (|n| + 1)^D + 1`, where `A` is the sum of the houses of the coefficients of `G`. -/
theorem _root_.solution {G : (𝓞 K)[X][X]} (hm : G.Monic) {D : ℕ}
    (hD : ∀ i, (G.coeff i).natDegree ≤ D) (n : ℤ) {μ : 𝓞 K}
    (hμ : (G.map (evalRingHom (n : 𝓞 K))).eval μ = 0) :
    house (algebraMap (𝓞 K) K μ) ≤ (∑ i ∈ Finset.range G.natDegree, ∑ j ∈ Finset.range (D + 1),
      house (algebraMap (𝓞 K) K ((G.coeff i).coeff j))) * (|(n : ℝ)| + 1) ^ D + 1 := by
  set A := ∑ i ∈ Finset.range G.natDegree, ∑ j ∈ Finset.range (D + 1),
      house (algebraMap (𝓞 K) K ((G.coeff i).coeff j))
  set p : K[X] := (G.map (evalRingHom (n : 𝓞 K))).map (algebraMap (𝓞 K) K)
  have hp : p.Monic := (hm.map _).map _
  have hpd : p.natDegree = G.natDegree := by
    rw [(hm.map _).natDegree_map, hm.natDegree_map]
  have hz : p.eval (algebraMap (𝓞 K) K μ) = 0 := by
    rw [eval_map, eval₂_hom, hμ, map_zero]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| + 1 := le_add_of_nonneg_left (abs_nonneg _)
  refine house_le_of_monic_of_eval_eq_zero hp hz
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ house_nonneg _)
      (pow_nonneg (by positivity) _)) fun i hi ↦ ?_
  rw [hpd] at hi
  have hcoeff : p.coeff i = ∑ j ∈ Finset.range (D + 1),
      algebraMap (𝓞 K) K ((G.coeff i).coeff j) * (n : K) ^ j := by
    rw [coeff_map, coeff_map, coe_evalRingHom,
      eval_eq_sum_range' (Nat.lt_succ_of_le (hD i)), map_sum]
    simp
  rw [hcoeff]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ j ∈ Finset.range (D + 1), house (algebraMap (𝓞 K) K ((G.coeff i).coeff j) * (n : K) ^ j)
      ≤ ∑ j ∈ Finset.range (D + 1),
          house (algebraMap (𝓞 K) K ((G.coeff i).coeff j)) * (|(n : ℝ)| + 1) ^ D := by
        refine Finset.sum_le_sum fun j hj ↦ (house_mul_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
        rw [← Int.cast_pow, house_intCast, Int.cast_abs, Int.cast_pow, abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith) j).trans
          (pow_le_pow_right₀ hn1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    _ = (∑ j ∈ Finset.range (D + 1), house (algebraMap (𝓞 K) K ((G.coeff i).coeff j))) *
          (|(n : ℝ)| + 1) ^ D := (Finset.sum_mul _ _ _).symm
    _ ≤ A * (|(n : ℝ)| + 1) ^ D := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
        exact Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.range (D + 1),
          house (algebraMap (𝓞 K) K ((G.coeff i).coeff j)))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ house_nonneg _) (Finset.mem_range.2 hi)







end NumberField


namespace Polynomial

open NumberField

variable {K : Type*} [Field K] [NumberField K]



























end Polynomial

end POLY

end
