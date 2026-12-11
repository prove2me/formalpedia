-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T36_critical_km1_1_global_half_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:08:22.566194+00:00
-- url     : https://prove2.me/submissions/b6e53924-01c8-4d8e-bfad-ab9aaa313772

theorem solution (s y : Int) :
    ((s + 1) * (s + 1)) * ((y + 2) * (y + 2)) - 2 * (s * y) * (4 * s + y + 6) =
    (s * y - 2 * s - 2) * (s * y - 2 * s - 2) + y * y + 4 * y := by
  have sqs : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have sqy : (y + 2) * (y + 2) = y * y + 4 * y + 4 := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have sqR : (s * y - 2 * s - 2) * (s * y - 2 * s - 2) =
             (s * s) * (y * y) - 4 * (s * s * y) - 4 * (s * y) + 4 * (s * s) + 8 * s + 4 := by
    simp only [Int.sub_mul, Int.mul_sub]
    have e1 : s * y * (s * y) = (s * s) * (y * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc y s y, Int.mul_comm y s, Int.mul_assoc s y y, ← Int.mul_assoc s s]
    have e2 : s * y * (2 * s) = 2 * (s * s * y) := by
      rw [Int.mul_assoc, Int.mul_comm y (2 * s), ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm s 2, Int.mul_assoc 2 s, Int.mul_assoc 2 (s * s)]
    have e3 : 2 * s * (s * y) = 2 * (s * s * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc s s y]
    have e4 : 2 * s * (2 * s) = 4 * (s * s) := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 2, Int.mul_comm s 2, Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2]; rfl
    have e5 : s * y * 2 = 2 * (s * y) := Int.mul_comm _ _
    rw [e1, e2, e3, e4, e5]; omega
  rw [sqs, sqy, sqR]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul]
  have f1 : s * s * (4 * y) = 4 * (s * s * y) := by rw [← Int.mul_assoc, Int.mul_comm (s * s) 4, Int.mul_assoc]
  have f2 : s * s * 4 = 4 * (s * s) := Int.mul_comm _ _
  have f3 : 2 * s * (y * y) = 2 * (s * (y * y)) := Int.mul_assoc 2 s (y * y)
  have f4 : 2 * s * (4 * y) = 8 * (s * y) := by
    rw [Int.mul_assoc, ← Int.mul_assoc s 4, Int.mul_comm s 4, Int.mul_assoc 4 s y, ← Int.mul_assoc 2 4]; rfl
  have f5 : 2 * (s * y) * (4 * s) = 8 * (s * s * y) := by
    have g1 : s * y * (4 * s) = 4 * (s * s * y) := by
      rw [Int.mul_assoc, Int.mul_comm y (4 * s), ← Int.mul_assoc s (4 * s) y, ← Int.mul_assoc s 4 s,
          Int.mul_comm s 4, Int.mul_assoc 4 s s, Int.mul_assoc 4 (s * s) y]
    rw [Int.mul_assoc 2 (s * y) (4 * s), g1, ← Int.mul_assoc 2 4]; rfl
  have f6 : 2 * (s * y) * y = 2 * (s * (y * y)) := by rw [Int.mul_assoc, Int.mul_assoc]
  have f7 : 2 * (s * y) * 6 = 12 * (s * y) := by rw [Int.mul_comm _ 6, ← Int.mul_assoc]; rfl
  rw [f1, f2, f3, f4, f5, f6, f7]; omega
