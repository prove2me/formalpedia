-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.cap_output
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:06:15.389819+00:00
-- url     : https://prove2.me/submissions/5b471d7f-6974-44fa-b12b-3e186d2bfedc

import Mathlib
set_option autoImplicit false
theorem solution (reads : List (ℤ × ℤ)) (L : ℕ) (P : ℤ × ℤ → Bool) :
    ((reads.take L).filter P).Sublist (reads.filter P) ∧
      (reads.length ≤ L → (reads.take L).filter P = reads.filter P) := by
  refine ⟨(List.take_sublist L reads).filter P, fun h => ?_⟩
  rw [List.take_of_length_le h]
