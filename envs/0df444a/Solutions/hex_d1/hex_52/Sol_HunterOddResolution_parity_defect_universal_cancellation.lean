-- Prove2me | solution 1 for HunterOddResolution.parity_defect_universal_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:52:39.183343+00:00
-- url     : https://prove2.me/submissions/3504b355-255c-4223-a7d6-54aa4271306d

theorem solution (k : Int) :
    144 + 64 * (k - 2) - 64 * (k - 1) = 80 ∧ 4 * 20 = 80 := by
  constructor
  · rw [Int.mul_sub, Int.mul_sub]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    calc
      144 + (64 * k + -(64 * 2)) + (-(64 * k) + 64 * 1)
        = (64 * k + -(64 * k)) + (144 + -(64 * 2) + 64 * 1) := by
            simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
      _ = 80 := by rw [Int.add_right_neg, Int.zero_add]; decide
  · decide
