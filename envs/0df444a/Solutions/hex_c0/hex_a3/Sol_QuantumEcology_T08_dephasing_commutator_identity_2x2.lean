-- Prove2me | solution 1 for QuantumEcology.T08_dephasing_commutator_identity_2x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:15:00.004624+00:00
-- url     : https://prove2.me/submissions/ff7e98ff-4ea3-4285-bca1-a797207f9ac2

theorem solution (y1 y2 y3 s1 s2 s3 : Int) :
    -- 2 * Tr(Y * D_deph(Y*S + S*Y)) / 2 = 2 * y2 * (y1*s2 + y2*s3 + s1*y2 + s2*y3)
    -- Tr(Y^2 * D_deph(S)) = 2 * (y1*y2 + y2*y3) * s2
    2 * y2 * (y1 * s2 + y2 * s3 + s1 * y2 + s2 * y3) - 2 * (y1 * y2 + y2 * y3) * s2
    = 2 * (y2 * y2) * (s1 + s3) := by
  simp only [Int.add_mul, Int.mul_add]
  have p1 : 2 * y2 * (y1 * s2) = 2 * (s2 * (y1 * y2)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p2 : 2 * y2 * (y2 * s3) = 2 * (s3 * (y2 * y2)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p3 : 2 * y2 * (s1 * y2) = 2 * (s1 * (y2 * y2)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p4 : 2 * y2 * (s2 * y3) = 2 * (s2 * (y2 * y3)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p5 : 2 * (y1 * y2) * s2 = 2 * (s2 * (y1 * y2)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p6 : 2 * (y2 * y3) * s2 = 2 * (s2 * (y2 * y3)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p7 : 2 * (y2 * y2) * s1 = 2 * (s1 * (y2 * y2)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p8 : 2 * (y2 * y2) * s3 = 2 * (s3 * (y2 * y2)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [p1, p2, p3, p4, p5, p6, p7, p8]
  omega
