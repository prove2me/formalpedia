-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a266610
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:15.944107+00:00
-- url     : https://prove2.me/submissions/96dc6993-ca45-4383-8785-0f5f525140b1

import Mathlib
import Definitions.hex_28.hex_59.Def_Sublemma_Rem_oeis_a266610

set_option autoImplicit false

open Problem
open PowerSeries

open Problem Finset PowerSeries in
theorem solution :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 16 * a (n - 2) + a (n - 4) - 16 * a (n - 6)) ∧
    A = (1 - 11 * X ^ 2 + 100 * X ^ 3 - 80 * X ^ 4 + 440 * X ^ 5) *
      ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 + X ^ 2))⁻¹ ∧
    (∀ n : ℕ, Odd n → (a n : ℚ) = 2 * 4 ^ n + 2 - 10 * ((n % 4 : ℕ) : ℚ)) ∧
    (∀ n : ℕ, Even n → (a n : ℚ) = 5 ^ ((n % 4) / 2)) := by
  have so : ∀ k : ℕ, state 41 (4 * k) = (fun x => decide (x = 4 * (k : ℤ))) ∧ state 41 (4 * k + 1) = (fun x => decide ¬(4 * (k : ℤ) - 1 ≤ x ∧ x ≤ 4 * (k : ℤ) + 1)) ∧
      state 41 (4 * k + 2) = (fun x => decide (x = 4 * (k : ℤ) + 2 ∨ x = 4 * (k : ℤ))) ∧ state 41 (4 * k + 3) = (fun x => decide ¬(x = 4 * (k : ℤ) + 3 ∨ x = 4 * (k : ℤ) + 2 ∨ x = 4 * (k : ℤ) ∨ x = 4 * (k : ℤ) - 1)) := by
    have s : ∀ k : ℤ, step 41 (fun x => decide (x = 4 * k)) = (fun x => decide ¬(4 * k - 1 ≤ x ∧ x ≤ 4 * k + 1)) ∧ step 41 (fun x => decide ¬(4 * k - 1 ≤ x ∧ x ≤ 4 * k + 1)) = (fun x => decide (x = 4 * k + 2 ∨ x = 4 * k)) ∧
        step 41 (fun x => decide (x = 4 * k + 2 ∨ x = 4 * k)) = (fun x => decide ¬(x = 4 * k + 3 ∨ x = 4 * k + 2 ∨ x = 4 * k ∨ x = 4 * k - 1)) ∧ step 41 (fun x => decide ¬(x = 4 * k + 3 ∨ x = 4 * k + 2 ∨ x = 4 * k ∨ x = 4 * k - 1)) = (fun x => decide (x = 4 * (k + 1))) := fun k => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> funext x <;> rcases (by omega : x < 4 * k - 3 ∨ x = 4 * k - 3 ∨ x = 4 * k - 2 ∨ x = 4 * k - 1 ∨ x = 4 * k ∨ x = 4 * k + 1 ∨ x = 4 * k + 2 ∨ x = 4 * k + 3 ∨ x = 4 * k + 4 ∨ x = 4 * k + 5 ∨ 4 * k + 5 < x) with h|h|h|h|h|h|h|h|h|h|h <;>
        first | omega | (simp (disch := omega) only [step, decide_eq_true, decide_eq_false] <;> decide)
    intro k; induction k with
    | zero =>
      have h : state 41 (4 * 0) = (fun x => decide (x = 4 * ((0 : ℕ) : ℤ))) := by funext x; show decide (x = 0) = _; simp
      have h1 := (congrArg (step 41) h).trans (s _).1; have h2 := (congrArg (step 41) h1).trans (s _).2.1
      exact ⟨h, h1, h2, (congrArg (step 41) h2).trans (s _).2.2.1⟩
    | succ k ih =>
      have h : state 41 (4 * (k + 1)) = (fun x => decide (x = 4 * ((k + 1 : ℕ) : ℤ))) := (congrArg (step 41) ih.2.2.2).trans (by rw [(s _).2.2.2]; push_cast; rfl)
      have h1 := (congrArg (step 41) h).trans (s _).1; have h2 := (congrArg (step 41) h1).trans (s _).2.1
      exact ⟨h, h1, h2, (congrArg (step 41) h2).trans (s _).2.2.1⟩
  have K : ∀ n (f : ℕ → ℚ) r, ∑ i ∈ range (2 * n + 1), f i = r → (∀ i < 2 * n + 1, ((state 41 n (↑n - ↑i)).toNat : ℚ) * 2 ^ i = f i) → (a n : ℚ) = r :=
    fun n f r e h => by rw [a, rowValue, ← e]; push_cast; exact sum_congr rfl fun i hi => h i (mem_range.1 hi)
  have v : ∀ k : ℕ, (a (4 * k) : ℚ) = 1 ∧ (a (4 * k + 1) : ℚ) = 2 * 4 ^ (4 * k + 1) - 8 ∧ (a (4 * k + 2) : ℚ) = 5 ∧
      (a (4 * k + 3) : ℚ) = 2 * 4 ^ (4 * k + 3) - 28 := fun k => by
    refine ⟨K _ (fun i => if i = 0 then 1 else 0) _ ?_ ?_, K _ (fun i => 2 ^ i - ((if i = 0 then 1 else 0) + (if i = 1 then 2 else 0) + if i = 2 then 4 else 0)) _ ?_ ?_, K _ (fun i => (if i = 0 then 1 else 0) + if i = 2 then 4 else 0) _ ?_ ?_, K _ (fun i => 2 ^ i - ((if i = 0 then 1 else 0) + (if i = 1 then 2 else 0) + (if i = 3 then 8 else 0) + if i = 4 then 16 else 0)) _ ?_ ?_⟩
    all_goals try (intro i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 4 < i) with rfl|rfl|rfl|rfl|rfl|h <;>
      simp (disch := omega) only [so, decide_eq_true, decide_eq_false] <;> simp (disch := omega) [if_neg] <;> norm_num)
    all_goals simp (disch := omega) only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_range, if_pos]
    all_goals first | (norm_num; done) | (rw [geom_sum_eq (by norm_num), pow_succ, pow_mul]; norm_num; ring)
  have rq : ∀ n, 5 < n → (a n : ℚ) = 16 * a (n - 2) + a (n - 4) - 16 * a (n - 6) := fun n hn => by
    obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4 * (k + 1) + 2 ∨ n = 4 * (k + 1) + 3 ∨ n = 4 * (k + 2) ∨ n = 4 * (k + 2) + 1 :=
      ⟨(n - 6) / 4, by omega⟩
    · rw [show 4*(k+1)+2-2 = 4*(k+1) by omega, show 4*(k+1)+2-4 = 4*k+2 by omega,
        show 4*(k+1)+2-6 = 4*k by omega, (v _).1, (v _).1, (v _).2.2.1, (v _).2.2.1]; norm_num
    · rw [show 4*(k+1)+3-2 = 4*(k+1)+1 by omega, show 4*(k+1)+3-4 = 4*k+3 by omega,
        show 4*(k+1)+3-6 = 4*k+1 by omega, (v _).2.1, (v _).2.1, (v _).2.2.2, (v _).2.2.2]; ring
    · rw [show 4*(k+2)-2 = 4*(k+1)+2 by omega, show 4*(k+2)-4 = 4*(k+1) by omega,
        show 4*(k+2)-6 = 4*k+2 by omega, (v _).1, (v _).1, (v _).2.2.1, (v _).2.2.1]; norm_num
    · rw [show 4*(k+2)+1-2 = 4*(k+1)+3 by omega, show 4*(k+2)+1-4 = 4*(k+1)+1 by omega,
        show 4*(k+2)+1-6 = 4*k+3 by omega, (v _).2.1, (v _).2.1, (v _).2.2.2, (v _).2.2.2]; ring
  refine ⟨fun n hn => by exact_mod_cast rq n hn, ?_, fun n hn => ?_, fun n hn => ?_⟩
  rotate_left
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 4 * k + 1 ∨ n = 4 * k + 3 := ⟨n / 4, by rcases hn with ⟨j, rfl⟩; omega⟩
    · rw [(v k).2.1, show (4 * k + 1) % 4 = 1 by omega]; push_cast; ring
    · rw [(v k).2.2.2, show (4 * k + 3) % 4 = 3 by omega]; push_cast; ring
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 2 := ⟨n / 4, by rcases hn with ⟨j, rfl⟩; omega⟩
    · rw [(v k).1, show 4 * k % 4 / 2 = 0 by omega]; norm_num
    · rw [(v k).2.2.1, show (4 * k + 2) % 4 / 2 = 1 by omega]; norm_num
  rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have v0 := v 0; have v1 := v 1
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 6) = 16 * g (k + 4) + g (k + 2) - 16 * g k := fun k => by subst hg; exact rq (k + 6) (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ : g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 5 ∧ g 3 = 100 ∧ g 4 = 1 ∧ g 5 = 2040 := by
    subst hg; exact ⟨v0.1, v0.2.1.trans (by norm_num), v0.2.2.1, v0.2.2.2.trans (by norm_num), v1.1, v1.2.1.trans (by norm_num)⟩
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 + X ^ 2)) =
    g - 16 * (g * X ^ 2) - g * X ^ 4 + 16 * (g * X ^ 6) by intro; ring]
  rcases k with _|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, h0, h1, h2, h3, h4, h5, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
