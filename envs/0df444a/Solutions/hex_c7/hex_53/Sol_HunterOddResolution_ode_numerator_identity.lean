-- Prove2me | solution 1 for HunterOddResolution.ode_numerator_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:54:03.07028+00:00
-- url     : https://prove2.me/submissions/0cfb879a-840e-43c2-b6aa-8e0cb3e23614

theorem solution (a b t : Int) :
    (a + 1 - (b + 1) * t) + (t - 1) = a - b * t := by
  rw [Int.add_mul, Int.one_mul]
  simp only [Int.sub_eq_add_neg, Int.neg_add]
  calc
    a + 1 + (-(b * t) + -t) + (t + -1)
      = a + -(b * t) + (1 + -1) + (-t + t) := by
          simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
    _ = a + -(b * t) := by simp [Int.add_right_neg, Int.add_left_neg]
