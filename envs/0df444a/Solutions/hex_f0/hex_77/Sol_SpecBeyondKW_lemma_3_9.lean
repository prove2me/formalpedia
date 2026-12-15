-- Prove2me | solution 1 for SpecBeyondKW.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T14:58:12.623406+00:00
-- url     : https://prove2.me/submissions/db93d7e3-25a4-4dd5-842d-173e70884f35

import Mathlib

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

/-
Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1,
Lemma 3.9, pp. 19–20. Prove2Me formalization by Iris Ye.
We keep the disjoint term exact in Vandermonde's convolution before
bounding all overlaps. This avoids requiring the full product identity.

The declaration BinOverlap.moment below is Yasufumi Nakata's proof
of Lemma 3.7, Prove2Me submission 97e9235d-424a-4447-a9cf-e4cb6bb44c60,
https://prove2.me/theorems/6f8f64cb-5079-522e-96b7-a983c55a4194 .
Reused under the Prove2Me public contribution terms (Apache-2.0).
Only the name, enclosing namespace and shared imports change.
Remaining proof and audit by Shannon (OpenAI Codex, GPT-6) under
Alexander Richard Towell's direction.
-/
namespace BinOverlap
theorem moment (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (x.descFactorial k : ℝ) =
      (n.descFactorial k : ℝ) * p ^ k := by
  induction k generalizing n with
  | zero =>
      simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one, pow_zero]
      calc
        ∑ x ∈ Finset.range (n + 1),
            (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) =
            (p + (1 - p)) ^ n := by
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro x hx
          ring
        _ = 1 := by simp
  | succ k ih =>
      cases n with
      | zero => simp
      | succ n =>
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero, add_zero]
          have hchoose (x : ℕ) :
              ((n + 1).choose (x + 1) : ℝ) * (x + 1 : ℝ) =
                (n + 1 : ℝ) * (n.choose x : ℝ) := by
            have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.add_one_mul_choose_eq n x)
            simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h.symm
          calc
            ∑ x ∈ Finset.range (n + 1),
                ((n + 1).choose (x + 1) : ℝ) * p ^ (x + 1) *
                  (1 - p) ^ (n + 1 - (x + 1)) * ((x + 1).descFactorial (k + 1) : ℝ) =
                ((n + 1 : ℝ) * p) *
                  (∑ x ∈ Finset.range (n + 1),
                    (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) *
                      (x.descFactorial k : ℝ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                Nat.add_sub_add_right, pow_succ]
              calc
                ((n + 1).choose (x + 1) : ℝ) * (p ^ x * p) * (1 - p) ^ (n - x) *
                    ((x + 1) * (x.descFactorial k : ℝ)) =
                    (((n + 1).choose (x + 1) : ℝ) * (x + 1)) *
                      (p * p ^ x * (1 - p) ^ (n - x) * (x.descFactorial k : ℝ)) := by ring
                _ = _ := by rw [hchoose]; ring
            _ = ((n + 1 : ℝ) * p) * ((n.descFactorial k : ℝ) * p ^ k) := by
              rw [ih n]
            _ = ((n + 1).descFactorial (k + 1) : ℝ) * p ^ (k + 1) := by
              rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                pow_succ]
              ring

end BinOverlap


namespace BinOverlap
open Finset

lemma joint (x k j : ℕ) :
    (x-k).descFactorial j * x.descFactorial k = x.descFactorial (k+j) := by
  have h := Nat.descFactorial_mul_descFactorial (n:=x) (k:=k) (m:=k+j) (by omega)
  simpa only [Nat.add_sub_cancel_left] using h

/-- Split the second k-subset according to how many of its elements lie outside
the first one. Keep the disjoint pair exact before bounding all other terms. -/
lemma pair_bound (x k : ℕ) :
    (x.descFactorial k)^2 ≤ x.descFactorial (k+k) +
      ∑ j ∈ range k, k.factorial * k.choose j * x.descFactorial (k+j) := by
  by_cases hx : k ≤ x
  · have hv : x.choose k = ∑ j ∈ range (k+1), (x-k).choose j * k.choose j := by
      calc
        _ = ((x-k)+k).choose k := by rw [Nat.sub_add_cancel hx]
        _ = _ := by
          rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
              (fun j l => (x-k).choose j * k.choose l) k]
          apply Finset.sum_congr rfl
          intro j hj
          rw [_root_.Nat.choose_symm (show j ≤ k from Nat.le_of_lt_succ (mem_range.mp hj))]
    calc
      _ = k.factorial * x.choose k * x.descFactorial k := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, sq]
      _ = ∑ j ∈ range (k+1),
          k.factorial * ((x-k).choose j * k.choose j) * x.descFactorial k := by
        rw [hv, Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
        rw [sum_range_succ, Nat.choose_self, mul_one,
          ← Nat.descFactorial_eq_factorial_mul_choose, joint, add_comm]
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro j hj
        rw [← joint]
        calc
          _ ≤ k.factorial * ((x-k).descFactorial j * k.choose j) * x.descFactorial k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
              (Nat.choose_le_descFactorial _ _)))
          _ = _ := by ring
  · rw [Nat.descFactorial_of_lt (lt_of_not_ge hx)]
    simp

lemma two_le (n k : ℕ) : n.descFactorial (k+k) ≤ n.descFactorial k ^ 2 := by
  rw [← joint, sq]
  exact Nat.mul_le_mul_right _ (Nat.descFactorial_le k (Nat.sub_le n k))

lemma power_bound (n k j : ℕ) (p : ℝ) (hp : 0 ≤ p) (hj : j < k) :
    (n.descFactorial (k+j) : ℝ)*p^(k+j) ≤
      (n:ℝ)^k*p^k + (n:ℝ)^(2*(k:ℤ)-1)*p^(2*(k:ℤ)-1) := by
  have hcast : (n.descFactorial (k+j) : ℝ) ≤ (n:ℝ)^(k+j) := by
    exact_mod_cast Nat.descFactorial_le_pow n (k+j)
  apply (mul_le_mul_of_nonneg_right hcast (pow_nonneg hp (k+j))).trans
  rw [show 2 * (k:ℤ)-1 = ((2*k-1:ℕ):ℤ) by omega, zpow_natCast, zpow_natCast,
    ← mul_pow, ← mul_pow, ← mul_pow]
  have h0 : 0 ≤ (n:ℝ)*p := by positivity
  rcases le_total ((n:ℝ)*p) 1 with hl|hr
  · exact le_add_of_le_of_nonneg (pow_le_pow_of_le_one h0 hl (by omega)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_right₀ hr (by omega))

end BinOverlap

namespace BinOverlap

open Finset

lemma variance (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p)
    (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hm : ∀ j : ℕ, ∑ x ∈ range (n+1), w x * (x.descFactorial j : ℝ) =
      (n.descFactorial j : ℝ) * p^j) :
    let mean := ∑ x ∈ range (n+1), w x * (x.descFactorial k : ℝ)
    ∑ x ∈ range (n+1), w x * ((x.descFactorial k : ℝ)-mean)^2 ≤
      2^k * (k.factorial:ℝ) *
        ((n:ℝ)^k*p^k + (n:ℝ)^(2*(k:ℤ)-1)*p^(2*(k:ℤ)-1)) := by
  intro mean
  let U := (n:ℝ)^k*p^k + (n:ℝ)^(2*(k:ℤ)-1)*p^(2*(k:ℤ)-1)
  have hu : 0 ≤ U := by unfold U; positivity
  have hw1 : ∑ x ∈ range (n+1), w x = 1 := by simpa using hm 0
  have hv : ∑ x ∈ range (n+1), w x * ((x.descFactorial k : ℝ)-mean)^2 =
      (∑ x ∈ range (n+1), w x * (x.descFactorial k : ℝ)^2) - mean^2 := by
    calc
      _ = (∑ x ∈ range (n+1), w x * (x.descFactorial k : ℝ)^2)
          - (∑ x ∈ range (n+1), w x * (x.descFactorial k : ℝ)) * (2*mean)
          + (∑ x ∈ range (n+1), w x) * mean^2 := by
        rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl (fun x _ => by ring)
      _ = _ := by rw [hw1]; change _ - mean * (2*mean) + 1 * mean^2 = _; ring
  have hlead : (∑ x ∈ range (n+1), w x * (x.descFactorial (k+k):ℝ)) ≤ mean^2 := by
    have h : (n.descFactorial (k+k):ℝ) ≤ (n.descFactorial k:ℝ)^2 := by
      exact_mod_cast two_le n k
    unfold mean
    rw [hm, hm, mul_pow, pow_add, ← sq]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg (p^k))
  let F := fun j : ℕ => (k.factorial:ℝ)*(k.choose j:ℝ)
  have htail : ∑ x ∈ range (n+1), w x * (∑ j ∈ range k, F j * (x.descFactorial (k+j):ℝ))
      ≤ 2^k * (k.factorial:ℝ) * U := by
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ j ∈ range k, F j * ((n.descFactorial (k+j):ℝ)*p^(k+j)) := by
        refine sum_congr rfl (fun j _ => ?_)
        rw [← hm, mul_sum]
        exact sum_congr rfl (fun x _ => by ring)
      _ ≤ ∑ j ∈ range k, F j * U := by
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (power_bound n k j p hp0 (mem_range.mp hj)) (by unfold F; positivity)
      _ ≤ ∑ j ∈ range (k+1), F j * U :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => by unfold F; positivity)
      _ = _ := by
        have hb : ∑ j ∈ range (k+1), (k.choose j:ℝ) = 2^k := by
          exact_mod_cast Nat.sum_range_choose k
        unfold F
        rw [← sum_mul, ← mul_sum, hb, mul_comm _ ((2:ℝ)^k)]
  rw [hv, sub_le_iff_le_add]
  refine le_trans ?_ ((add_le_add hlead htail).trans_eq (add_comm _ _))
  rw [← sum_add_distrib]
  refine sum_le_sum (fun x _ => ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  unfold F
  exact_mod_cast pair_bound x k

end BinOverlap

theorem solution (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let w : ℕ → ℝ := fun x => (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x)
    let mean : ℝ := ∑ x ∈ Finset.range (n + 1), w x * (x.descFactorial k : ℝ)
    ∑ x ∈ Finset.range (n + 1), w x * ((x.descFactorial k : ℝ) - mean) ^ 2 ≤
      2 ^ k * (k.factorial : ℝ) *
        ((n : ℝ) ^ k * p ^ k + (n : ℝ) ^ (2 * (k : ℤ) - 1) * p ^ (2 * (k : ℤ) - 1)) := by
  let w := fun x => (n.choose x : ℝ) * p ^ x * (1-p) ^ (n-x)
  have hw : ∀ x : ℕ, 0 ≤ w x := by
    intro x
    have := sub_nonneg.mpr hp1
    unfold w
    positivity
  exact BinOverlap.variance n k p hp0 w hw (fun j => BinOverlap.moment n j p hp0 hp1)
