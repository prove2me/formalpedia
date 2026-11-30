-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Greedy.group_hitting_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:55:27.424052+00:00
-- url     : https://prove2.me/submissions/b4712626-cdd9-482a-88c2-84713f8d63e1

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i) (N d : ℕ) (hd : 1 ≤ d)
    (τ : ℝ) (hτ : w 0 ≤ τ) (x : ℕ → ℕ)
    (hx : ∀ j < N / d, j * d ≤ x j ∧ x j < (j + 1) * d) :
    (range N).sum w - d * τ ≤ d * (range (N / d)).sum (fun j => w (x j)) := by
  set F := N / d with hF
  let g : ℕ → ℝ := fun i => if i < N then w i else 0
  have hg0 : ∀ i, 0 ≤ g i := fun i => by simp only [g]; split_ifs <;> simp [hw0]
  -- each next group is dominated by d * w (x j)
  have hgrp : ∀ j < F, (Ico ((j + 1) * d) ((j + 2) * d)).sum g ≤ d * w (x j) := by
    intro j hj
    have hle : ∀ i ∈ Ico ((j + 1) * d) ((j + 2) * d), g i ≤ w (x j) := by
      intro i hi
      rw [mem_Ico] at hi
      have hxi : x j ≤ i := by have := (hx j hj).2; omega
      simp only [g]; split_ifs
      · exact hw hxi
      · exact hw0 _
    have := sum_le_card_nsmul _ _ _ hle
    rw [Nat.card_Ico, nsmul_eq_mul] at this
    have hc : (j + 2) * d - (j + 1) * d = d := by
      rw [← Nat.sub_mul]; simp
    rw [hc] at this; exact this
  -- telescoping of consecutive groups
  have htel : ∀ K, (range K).sum (fun j => (Ico ((j + 1) * d) ((j + 2) * d)).sum g) =
      (Ico d ((K + 1) * d)).sum g := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, sum_Ico_consecutive]
      · nlinarith
      · nlinarith
  have hsum1 : (Ico d ((F + 1) * d)).sum g ≤ d * (range F).sum (fun j => w (x j)) := by
    rw [← htel, mul_sum]
    exact sum_le_sum fun j hj => hgrp j (mem_range.mp hj)
  -- the tail of the list is covered
  have hNF : N < (F + 1) * d := by
    have := Nat.lt_div_mul_add (a := N) (b := d) (by omega)
    rw [hF]; nlinarith [Nat.div_mul_le_self N d]
  have hcov : (Ico d N).sum w ≤ (Ico d ((F + 1) * d)).sum g := by
    by_cases hdN : d ≤ N
    · rw [← sum_Ico_consecutive g hdN hNF.le]
      have : (Ico d N).sum w = (Ico d N).sum g :=
        sum_congr rfl fun i hi => by simp only [g]; rw [if_pos (mem_Ico.mp hi).2]
      rw [this]
      have : 0 ≤ (Ico N ((F + 1) * d)).sum g := sum_nonneg fun i _ => hg0 i
      linarith
    · rw [Ico_eq_empty (by omega), sum_empty]
      exact sum_nonneg fun i _ => hg0 i
  -- the first group is bounded by d * τ
  have hfirst : (range N).sum w ≤ d * τ + (Ico d N).sum w := by
    by_cases hdN : d ≤ N
    · rw [range_eq_Ico, ← sum_Ico_consecutive w (Nat.zero_le d) hdN]
      have : (Ico 0 d).sum w ≤ d * τ := by
        have h := sum_le_card_nsmul (Ico 0 d) w τ (fun i _ => (hw (Nat.zero_le i)).trans hτ)
        simpa using h
      linarith
    · rw [Ico_eq_empty (by omega), sum_empty, add_zero]
      have h := sum_le_card_nsmul (range N) w τ (fun i _ => (hw (Nat.zero_le i)).trans hτ)
      rw [card_range, nsmul_eq_mul] at h
      have hτ0 : 0 ≤ τ := (hw0 0).trans hτ
      have : (N : ℝ) ≤ d := by exact_mod_cast (by omega : N ≤ d)
      nlinarith
  linarith
