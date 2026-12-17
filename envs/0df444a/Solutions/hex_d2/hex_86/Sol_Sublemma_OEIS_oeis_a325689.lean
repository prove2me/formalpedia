-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a325689
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:55.80936+00:00
-- url     : https://prove2.me/submissions/a84f1c79-9f17-441c-9a71-27a482d3cd8b

import Mathlib
import Definitions.hex_86.hex_be.Def_Sublemma_Rem_oeis_a325689

set_option autoImplicit false

open Problem

namespace R325689
open Finset Problem

private abbrev I (n : ℕ) := Icc 1 n
private abbrev valid (n x y : ℕ) :=
  x + y < n ∧ 2 * x ≠ n ∧ 2 * y ≠ n ∧ 2 * (x + y) ≠ n

private theorem count (n a b : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h : ∀ y, (1 ≤ y ∧ y ≤ n ∧ p y) ↔ (a ≤ y ∧ y ≤ b)) :
    (∑ y ∈ I n, if p y then 1 else 0) = b + 1 - a := by
  rw [← card_filter]
  have e : (I n).filter p = Icc a b := by
    ext y
    simpa only [I, mem_filter, mem_Icc, and_assoc] using h y
  rw [e, Nat.card_Icc]

private theorem sum_z (n x y : ℕ) :
    (∑ z ∈ I n, if x + y + z = n ∧ x ≠ y + z ∧ y ≠ x + z ∧ z ≠ x + y then 1 else 0) =
    if valid n x y then 1 else 0 := by
  unfold valid
  by_cases h : x + y < n
  · rw [sum_eq_single_of_mem (n - x - y) (mem_Icc.mpr ⟨by omega, by omega⟩)]
    · split_ifs <;> omega
    · intro b _ hb
      split_ifs <;> omega
  · rw [if_neg (by omega : ¬ (x + y < n ∧ 2 * x ≠ n ∧ 2 * y ≠ n ∧ 2 * (x + y) ≠ n))]
    apply sum_eq_zero
    intro b hb
    have := mem_Icc.mp hb
    split_ifs <;> omega

private theorem pairs (n : ℕ) :
    a n = ∑ x ∈ I n, ∑ y ∈ I n, if valid n x y then 1 else 0 := by
  rw [a, card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product]
  exact sum_congr rfl fun y _ => sum_z n x y

private theorem triangle (k : ℕ) : 2 * (∑ x ∈ I k, (k - x)) + k = k * k := by
  induction k with
  | zero => simp [I]
  | succ k ih =>
    have h : ∑ x ∈ I k, (k + 1 - x) = ∑ x ∈ I k, ((k - x) + 1) :=
      sum_congr rfl fun x hx => by have := mem_Icc.mp hx; omega
    change 2 * (∑ x ∈ Icc 1 (k + 1), (k + 1 - x)) + (k + 1) = (k + 1) * (k + 1)
    rw [sum_Icc_succ_top (show 1 ≤ k + 1 by omega), Nat.sub_self, add_zero, h, sum_add_distrib]
    simp only [sum_const, I, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at *
    nlinarith

private theorem total (n : ℕ) (hn : 1 ≤ n) :
    2 * (∑ x ∈ I n, ∑ y ∈ I n, if x + y < n then 1 else 0) + 3 * n = n * n + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h (x : ℕ) : (∑ y ∈ I (k + 1), if x + y < k + 1 then 1 else 0) = k - x :=
    (count _ 1 (k - x) _ (fun y => by omega)).trans (by omega)
  simp_rw [h]
  rw [show I (k + 1) = Icc 1 (k + 1) from rfl, sum_Icc_succ_top (show 1 ≤ k + 1 by omega)]
  have := triangle k
  simp only [Nat.sub_succ, Nat.sub_self, Nat.pred_zero, add_zero]
  nlinarith

private theorem odd (m : ℕ) : a (2 * m + 1) + m = 2 * (m * m) := by
  have h := total (2 * m + 1) (by omega)
  have e (x y : ℕ) : valid (2 * m + 1) x y ↔ x + y < 2 * m + 1 := by unfold valid; omega
  simp only [pairs, e]
  nlinarith

private theorem even (m : ℕ) (hm : 1 ≤ m) : a (2 * m) + 6 * m = 2 * (m * m) + 4 := by
  have c₁ (x : ℕ) : (∑ y ∈ I (2 * m), if x = m ∧ y < m then 1 else 0) =
      if x = m then m - 1 else 0 := by
    split_ifs with h
    · exact (count _ 1 (m - 1) _ (fun y => by omega)).trans (by omega)
    · simp [h]
  have c₂ (x : ℕ) : (∑ y ∈ I (2 * m), if y = m ∧ x < m then 1 else 0) =
      if x < m then 1 else 0 := by
    split_ifs with h
    · exact (count _ m m _ (fun y => by omega)).trans (by omega)
    · simp [h]
  have c₃ (x : ℕ) : (∑ y ∈ I (2 * m), if x + y = m then 1 else 0) =
      if x < m then 1 else 0 := by
    split_ifs with h
    · exact (count _ (m - x) (m - x) _ (fun y => by omega)).trans (by omega)
    · exact (count _ 1 0 _ (fun y => by omega)).trans (by omega)
  have e (x) (hx : x ∈ I (2 * m)) (y) (hy : y ∈ I (2 * m)) :
      (if valid (2 * m) x y then 1 else 0) +
      ((if x = m ∧ y < m then 1 else 0) + (if y = m ∧ x < m then 1 else 0) +
        (if x + y = m then 1 else 0)) = if x + y < 2 * m then 1 else 0 := by
    have := mem_Icc.mp hx
    have := mem_Icc.mp hy
    unfold valid
    split_ifs <;> omega
  have eqn := sum_congr rfl (fun x hx => sum_congr rfl (e x hx))
  simp only [sum_add_distrib, c₁, c₂, c₃, ← pairs] at eqn
  have b : (∑ x ∈ I (2 * m), if x < m then 1 else 0) = m - 1 :=
    (count _ 1 (m - 1) _ (fun y => by omega)).trans (by omega)
  have ha : m ∈ I (2 * m) := mem_Icc.mpr ⟨hm, by omega⟩
  simp only [b, Finset.sum_ite_eq', ha, if_true] at eqn
  have := total (2 * m) (by omega)
  have hm' : m - 1 + 1 = m := by omega
  nlinarith

end R325689

open Problem in
theorem solution : ∀ n : ℕ, 1 ≤ n →
    (a n : ℤ) = -(5 + 3 * (-1) ^ n - 2 * (n : ℤ)) * ((n : ℤ) - 2) / 4 := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h := R325689.even m (by omega)
    zify at h
    rw [(even_two_mul m).neg_one_pow]
    refine Int.eq_ediv_of_mul_eq_left (by decide) ?_
    push_cast
    linarith
  · have h := R325689.odd m
    zify at h
    rw [(odd_two_mul_add_one m).neg_one_pow]
    refine Int.eq_ediv_of_mul_eq_left (by decide) ?_
    push_cast
    linarith
