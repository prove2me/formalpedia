-- Prove2me | solution 1 for erdos349_floor_3_halves_odd_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:17:45.730366+00:00
-- url     : https://prove2.me/submissions/dd20b467-75bb-4810-b0bb-ee78f3b8d894

import Mathlib

open Finset

theorem solution
    (bound : ∀ (x : ℝ) (N : ℕ),
      let a := fun n : ℕ => x * (3 / 2 : ℝ) ^ n
      let f := fun n => Int.fract (a n)
      (∑ n ∈ range N, if 1 / 2 ≤ f n then 1 else 0) ≤
        (∑ n ∈ range N, if 1 / 3 ≤ f n ∧ f n < 2 / 3 then 1 else 0) +
        ((range N).filter fun n => Odd ⌊a n⌋).card + 1)
    (gap : ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N > M,
      let f := fun n : ℕ => Int.fract ((3 / 2 : ℝ) ^ n)
      N + d * (∑ n ∈ range N, if 1 / 3 ≤ f n ∧ f n < 2 / 3 then 1 else 0) ≤
        d * (∑ n ∈ range N, if 1 / 2 ≤ f n then 1 else 0)) :
    {n : ℕ | Odd ⌊(3 / 2 : ℝ) ^ n⌋}.Infinite := by
  obtain ⟨d, _, h⟩ := gap
  intro finite
  obtain ⟨N, hN, hgap⟩ := h (d * (finite.toFinset.card + 1))
  have hcard : ((range N).filter fun n => Odd ⌊(3 / 2 : ℝ) ^ n⌋).card ≤
      finite.toFinset.card := by
    apply card_le_card
    intro n hn
    exact finite.mem_toFinset.mpr (mem_filter.mp hn).2
  have hb := bound 1 N
  simp only [one_mul] at hb
  have hle := hgap.trans (Nat.mul_le_mul_left d hb)
  rw [add_assoc, Nat.mul_add, add_comm] at hle
  have hsmall := Nat.mul_le_mul_left d (Nat.add_le_add_right hcard 1)
  exact (not_le_of_gt hN) ((Nat.le_of_add_le_add_left hle).trans hsmall)
