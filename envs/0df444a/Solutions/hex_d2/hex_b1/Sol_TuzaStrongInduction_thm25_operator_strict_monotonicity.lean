-- Prove2me | solution 1 for TuzaStrongInduction.thm25_operator_strict_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:39:59.254405+00:00
-- url     : https://prove2.me/submissions/b436d010-a472-44b7-950c-72e097bbd4c4

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution (p1 q1 p2 q2 : Int) :
    9 * (105 * q2 - 11 * p2) * (85 * q1 - 9 * p1)
    - 9 * (105 * q1 - 11 * p1) * (85 * q2 - 9 * p2)
    = 90 * (p2 * q1 - p1 * q2) := by
  have e1 : (105 * q2 - 11 * p2) * (85 * q1 - 9 * p1)
            = 8925 * (q2 * q1) - 945 * (q2 * p1) - 935 * (p2 * q1) + 99 * (p2 * p1) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have c1 : 105 * (q2 * (85 * q1)) = 8925 * (q2 * q1) := by
      calc 105 * (q2 * (85 * q1)) = 105 * (85 * (q2 * q1)) := by
            rw [← Int.mul_assoc q2 85 q1, Int.mul_comm q2 85, Int.mul_assoc]
        _ = 8925 * (q2 * q1) := by rw [← Int.mul_assoc]; rfl
    have c2 : 105 * (q2 * (9 * p1)) = 945 * (q2 * p1) := by
      calc 105 * (q2 * (9 * p1)) = 105 * (9 * (q2 * p1)) := by
            rw [← Int.mul_assoc q2 9 p1, Int.mul_comm q2 9, Int.mul_assoc]
        _ = 945 * (q2 * p1) := by rw [← Int.mul_assoc]; rfl
    have c3 : 11 * (p2 * (85 * q1)) = 935 * (p2 * q1) := by
      calc 11 * (p2 * (85 * q1)) = 11 * (85 * (p2 * q1)) := by
            rw [← Int.mul_assoc p2 85 q1, Int.mul_comm p2 85, Int.mul_assoc]
        _ = 935 * (p2 * q1) := by rw [← Int.mul_assoc]; rfl
    have c4 : 11 * (p2 * (9 * p1)) = 99 * (p2 * p1) := by
      calc 11 * (p2 * (9 * p1)) = 11 * (9 * (p2 * p1)) := by
            rw [← Int.mul_assoc p2 9 p1, Int.mul_comm p2 9, Int.mul_assoc]
        _ = 99 * (p2 * p1) := by rw [← Int.mul_assoc]; rfl
    omega
  have e2 : (105 * q1 - 11 * p1) * (85 * q2 - 9 * p2)
            = 8925 * (q2 * q1) - 945 * (p2 * q1) - 935 * (q2 * p1) + 99 * (p2 * p1) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have c1 : 105 * (q1 * (85 * q2)) = 8925 * (q2 * q1) := by
      calc 105 * (q1 * (85 * q2)) = 105 * (85 * (q1 * q2)) := by
            rw [← Int.mul_assoc q1 85 q2, Int.mul_comm q1 85, Int.mul_assoc]
        _ = 8925 * (q2 * q1) := by rw [← Int.mul_assoc, Int.mul_comm q1 q2]; rfl
    have c2 : 105 * (q1 * (9 * p2)) = 945 * (p2 * q1) := by
      calc 105 * (q1 * (9 * p2)) = 105 * (9 * (q1 * p2)) := by
            rw [← Int.mul_assoc q1 9 p2, Int.mul_comm q1 9, Int.mul_assoc]
        _ = 945 * (p2 * q1) := by rw [← Int.mul_assoc, Int.mul_comm q1 p2]; rfl
    have c3 : 11 * (p1 * (85 * q2)) = 935 * (q2 * p1) := by
      calc 11 * (p1 * (85 * q2)) = 11 * (85 * (p1 * q2)) := by
            rw [← Int.mul_assoc p1 85 q2, Int.mul_comm p1 85, Int.mul_assoc]
        _ = 935 * (q2 * p1) := by rw [← Int.mul_assoc, Int.mul_comm p1 q2]; rfl
    have c4 : 11 * (p1 * (9 * p2)) = 99 * (p2 * p1) := by
      calc 11 * (p1 * (9 * p2)) = 11 * (9 * (p1 * p2)) := by
            rw [← Int.mul_assoc p1 9 p2, Int.mul_comm p1 9, Int.mul_assoc]
        _ = 99 * (p2 * p1) := by rw [← Int.mul_assoc, Int.mul_comm p1 p2]; rfl
    omega
  have d1 : 9 * (105 * q2 - 11 * p2) * (85 * q1 - 9 * p1)
            = 9 * ((105 * q2 - 11 * p2) * (85 * q1 - 9 * p1)) := Int.mul_assoc _ _ _
  have d2 : 9 * (105 * q1 - 11 * p1) * (85 * q2 - 9 * p2)
            = 9 * ((105 * q1 - 11 * p1) * (85 * q2 - 9 * p2)) := Int.mul_assoc _ _ _
  have cqp : q2 * p1 = p1 * q2 := Int.mul_comm q2 p1
  rw [d1, d2, e1, e2, cqp]
  omega
