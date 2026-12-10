-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.distance_p2_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:30:58.166778+00:00
-- url     : https://prove2.me/submissions/037791ba-d736-4704-ae17-d3e5be28beda

theorem solution (q : Int) :
    (2 * (q * q) - 2) * (2 * (q * q) + 4 * q - 4)
      - (3 * (q * q) + q - 2) * (3 * (q * q) - 2 * q)
    = -(q + 1) * (5 * (q * q * q) - 16 * (q * q) + 20 * q - 8) := by
  let q2 := q * q
  let q3 := q * q2
  let q4 := q2 * q2
  have hqq2 : q * (q * q) = q3 := rfl
  have hq2q2 : q2 * q2 = q4 := rfl
  have hq3q : q2 * q = q3 := by rw [Int.mul_comm]
  have hL1 : (2 * q2 - 2) * (2 * q2 + 4 * q - 4) =
      4 * q4 + 8 * q3 - 12 * q2 - 8 * q + 8 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
    have e1 : 2 * q2 * (2 * q2) = 4 * q4 := by
      rw [Int.mul_assoc 2 q2 (2 * q2), ← Int.mul_assoc q2 2 q2, Int.mul_comm q2 2,
          Int.mul_assoc 2 q2 q2, ← Int.mul_assoc 2 2 (q2 * q2)]
      rfl
    have e2 : 2 * q2 * (4 * q) = 8 * q3 := by
      rw [Int.mul_assoc 2 q2 (4 * q), ← Int.mul_assoc q2 4 q, Int.mul_comm q2 4,
          Int.mul_assoc 4 q2 q, hq3q, ← Int.mul_assoc 2 4 q3]
      rfl
    have e3 : 2 * q2 * 4 = 8 * q2 := by rw [Int.mul_comm (2 * q2) 4, ← Int.mul_assoc]; rfl
    have e4 : 2 * (2 * q2) = 4 * q2 := by rw [← Int.mul_assoc]; rfl
    have e5 : 2 * (4 * q) = 8 * q := by rw [← Int.mul_assoc]; rfl
    omega
  have hL2 : (3 * q2 + q - 2) * (3 * q2 - 2 * q) =
      9 * q4 - 3 * q3 - 8 * q2 + 4 * q := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have f1 : 3 * q2 * (3 * q2) = 9 * q4 := by
      rw [Int.mul_assoc 3 q2 (3 * q2), ← Int.mul_assoc q2 3 q2, Int.mul_comm q2 3,
          Int.mul_assoc 3 q2 q2, ← Int.mul_assoc 3 3 q4]
      rfl
    have f2 : 3 * q2 * (2 * q) = 6 * q3 := by
      rw [Int.mul_assoc 3 q2 (2 * q), ← Int.mul_assoc q2 2 q, Int.mul_comm q2 2,
          Int.mul_assoc 2 q2 q, hq3q, ← Int.mul_assoc 3 2 q3]
      rfl
    have f3 : q * (3 * q2) = 3 * q3 := by
      rw [← Int.mul_assoc q 3 q2, Int.mul_comm q 3, Int.mul_assoc 3 q q2]
    have f4 : q * (2 * q) = 2 * q2 := by
      rw [← Int.mul_assoc q 2 q, Int.mul_comm q 2, Int.mul_assoc 2 q q]
    have f5 : 2 * (3 * q2) = 6 * q2 := by rw [← Int.mul_assoc]; rfl
    have f6 : 2 * (2 * q) = 4 * q := by rw [← Int.mul_assoc]; rfl
    omega
  have hR : -(q + 1) * (5 * q3 - 16 * q2 + 20 * q - 8) =
      -(5 * q4 - 11 * q3 + 4 * q2 + 12 * q - 8) := by
    rw [Int.neg_mul, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have g1 : q * (5 * q3) = 5 * q4 := by
      rw [← Int.mul_assoc q 5 q3, Int.mul_comm q 5, Int.mul_assoc 5 q q3]
      have hqq3 : q * q3 = q4 := by
        show q * (q * (q * q)) = (q * q) * (q * q)
        rw [Int.mul_assoc q q (q * q)]
      rw [hqq3]
    have g2 : q * (16 * q2) = 16 * q3 := by
      rw [← Int.mul_assoc q 16 q2, Int.mul_comm q 16, Int.mul_assoc 16 q q2]
    have g3 : q * (20 * q) = 20 * q2 := by
      rw [← Int.mul_assoc q 20 q, Int.mul_comm q 20, Int.mul_assoc 20 q q]
    have g4 : q * 8 = 8 * q := Int.mul_comm q 8
    omega
  have hq3_canon : q * q * q = q3 := by show (q * q) * q = q * (q * q); rw [Int.mul_assoc]
  rw [hq3_canon]
  change (2 * q2 - 2) * (2 * q2 + 4 * q - 4) - (3 * q2 + q - 2) * (3 * q2 - 2 * q) =
    -(q + 1) * (5 * q3 - 16 * q2 + 20 * q - 8)
  omega
