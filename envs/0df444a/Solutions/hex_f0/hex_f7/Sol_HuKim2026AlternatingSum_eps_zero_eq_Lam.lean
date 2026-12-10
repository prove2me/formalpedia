-- Prove2me | solution 1 for HuKim2026AlternatingSum.eps_zero_eq_Lam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:08:17.124225+00:00
-- url     : https://prove2.me/submissions/6751448f-03b5-4028-a97c-c6108bc0f5e5

import Mathlib
import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
open Polynomial
namespace HuKim2026AlternatingSum

lemma delta_lt (p : ℚ[X]) (hp : p ≠ 0) : (delta p).degree < p.degree := by
  unfold delta shift
  have hX : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have h1 : (p.comp (X + 1)).natDegree = p.natDegree := by
    rw [natDegree_comp, hX]; simp
  have h2 : (p.comp (X+1)).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [hX]; norm_num)]; rw [(by monicity! : (X+1:ℚ[X]).Monic).leadingCoeff]; simp
  have hne : p.comp (X+1) ≠ 0 := by
    intro h; rw [h] at h2; simp at h2; exact hp (leadingCoeff_eq_zero.mp h2.symm)
  have := degree_sub_lt (p := p.comp (X+1)) (q := p) ?_ hne ?_
  · exact lt_of_lt_of_eq this (by rw [degree_eq_natDegree hne, degree_eq_natDegree hp, h1])
  · rw [degree_eq_natDegree hne, degree_eq_natDegree hp, h1]
  · rw [h2]

lemma delta_iter_zero (f : ℚ[X]) : ∀ k, f.natDegree < k → delta^[k] f = 0 := by
  have key : ∀ k (g : ℚ[X]), g.natDegree < k → delta^[k] g = 0 := by
    intro k
    induction k with
    | zero => intro g h; omega
    | succ k ih =>
      intro g hg
      rw [Function.iterate_succ_apply]
      have hd0 : delta (0:ℚ[X]) = 0 := by simp [delta, shift]
      by_cases h0 : g = 0
      · subst h0; rw [hd0]; exact Function.iterate_fixed hd0 k
      · have := delta_lt g h0
        by_cases h1 : delta g = 0
        · rw [h1]; exact Function.iterate_fixed hd0 k
        · apply ih
          rw [degree_eq_natDegree h1, degree_eq_natDegree h0] at this
          have := Nat.cast_lt.mp this
          omega
  exact fun k h => key k f h

lemma delta_add (p q : ℚ[X]) : delta (p+q) = delta p + delta q := by
  simp [delta, shift, add_comp]; ring
lemma delta_smul (c : ℚ) (p : ℚ[X]) : delta (C c * p) = C c * delta p := by
  simp [delta, shift, mul_comp]; ring
lemma delta_iter_add (k : ℕ) (p q : ℚ[X]) : delta^[k] (p+q) = delta^[k] p + delta^[k] q := by
  induction k generalizing p q with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply, delta_add, ih]
lemma delta_iter_smul (k : ℕ) (c : ℚ) (p : ℚ[X]) : delta^[k] (C c * p) = C c * delta^[k] p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply, delta_smul, ih]

lemma avgInv_eq (f : ℚ[X]) (N : ℕ) (hN : f.natDegree < N) :
    avgInv f = ∑ k ∈ Finset.range N, C ((-1 / 2 : ℚ) ^ k) * delta^[k] f := by
  unfold avgInv
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx2; simp at hx hx2
    rw [delta_iter_zero f x (by omega)]; simp

lemma avgInv_add (p q : ℚ[X]) : avgInv (p+q) = avgInv p + avgInv q := by
  set N := max p.natDegree q.natDegree + max (p+q).natDegree 0 + 1
  rw [avgInv_eq (p+q) N (by omega), avgInv_eq p N (by omega), avgInv_eq q N (by omega)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [delta_iter_add]; ring

lemma avgInv_C_mul (c : ℚ) (p : ℚ[X]) : avgInv (C c * p) = C c * avgInv p := by
  have : (C c * p).natDegree ≤ p.natDegree := natDegree_C_mul_le _ _
  rw [avgInv_eq (C c * p) (p.natDegree+1) (by omega), avgInv_eq p (p.natDegree+1) (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [delta_iter_smul]; ring

end HuKim2026AlternatingSum
open HuKim2026AlternatingSum
theorem solution : eps 0 = Lam := by
  funext h
  unfold Lam eps
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [avgInv_add, eval_add, ← hp, ← hq, Polynomial.sum_add_index] <;> intros <;> simp [add_mul]
  | monomial n c =>
    simp only [Polynomial.sum_monomial_index, zero_mul]
    have : (monomial n c : ℚ[X]) = C c * X^n := by simp [C_mul_X_pow_eq_monomial]
    rw [this, avgInv_C_mul]; simp [euler]
