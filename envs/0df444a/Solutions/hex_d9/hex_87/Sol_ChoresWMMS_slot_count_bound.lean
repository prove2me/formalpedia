-- Prove2me | solution 1 for ChoresWMMS.slot_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:01:21.477122+00:00
-- url     : https://prove2.me/submissions/eabffcae-8761-4578-8727-d54c2e40dc32

import Mathlib

open Finset

theorem solution {N M : Type} [Fintype N] [Fintype M] [Nonempty N] (x : N → M → ℝ)
    (hx : ∀ i h, 0 ≤ x i h) (hcov : ∀ h, ∑ i, x i h = 1) :
    (Fintype.card M : ℝ) ≤ ∑ i, (⌈∑ h, x i h⌉₊ : ℝ) ∧
      ∑ i, (⌈∑ h, x i h⌉₊ : ℝ) < Fintype.card M + Fintype.card N := by
  have htot : ∑ i, ∑ h, x i h = (Fintype.card M : ℝ) := by
    rw [sum_comm]; simp [hcov]
  constructor
  · calc (Fintype.card M : ℝ) = ∑ i, ∑ h, x i h := htot.symm
      _ ≤ ∑ i, (⌈∑ h, x i h⌉₊ : ℝ) := sum_le_sum (fun i _ => Nat.le_ceil _)
  · calc ∑ i, (⌈∑ h, x i h⌉₊ : ℝ) < ∑ i, (∑ h, x i h + 1) :=
          sum_lt_sum_of_nonempty univ_nonempty
            (fun i _ => Nat.ceil_lt_add_one (sum_nonneg (fun h _ => hx i h)))
      _ = Fintype.card M + Fintype.card N := by
          rw [sum_add_distrib, htot]; simp
