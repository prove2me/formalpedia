-- Prove2me | solution 1 for HunterOddResolution.symmetric_zero_pad_residue_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:50:47.078454+00:00
-- url     : https://prove2.me/submissions/589e53d9-0a86-4262-b376-22c5a6b56ab9

theorem solution (r k : Int) :
    (r + 1) - (r + k - 1) = -(k - 2) := by
  rw [Int.neg_sub]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  calc
    r + 1 + (-r + -k + 1) = (r + -r) + (-k + (1 + 1)) := by
      simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
    _ = 2 + -k := by
      rw [Int.add_right_neg, Int.zero_add, Int.add_comm]; rfl
