-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.out_length_le_L
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:49:34.567489+00:00
-- url     : https://prove2.me/submissions/b5d8cc6d-ea8e-4e8c-ae4c-3e176877b8c3

import Mathlib
set_option autoImplicit false
theorem solution (reads : List (ℤ × ℤ)) (L : ℕ) (P : ℤ × ℤ → Bool) :
    ((reads.take L).filter P).length ≤ L ∧
      ((reads.take L).filter P).length ≤ reads.length := by
  constructor
  · calc ((reads.take L).filter P).length ≤ (reads.take L).length := List.length_filter_le _ _
      _ ≤ L := List.length_take_le _ _
  · calc ((reads.take L).filter P).length ≤ (reads.take L).length := List.length_filter_le _ _
      _ ≤ reads.length := List.length_take_le' _ _
