-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T05_classical_km1_1_global_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:00:42.48147+00:00
-- url     : https://prove2.me/submissions/50c420b6-6081-4294-b42c-aa2e225285fa

theorem solution (s : Int) :
    let s2 := s * s
    let s4 := s2 * s2
    27 * (s4 + 2 * s2 + 4 * s + 1) - 11 * ((s2 + 2 * s + 1) * (s2 + 2 * s + 1)) =
    4 * (((s - 2) * (s - 2)) * (4 * s2 + 5 * s + 1)) := by
  intro s2 s4
  let s3 := s * s2
  have m_s2_s : s2 * s = s3 := Int.mul_comm _ _
  have hL : (s2 + 2 * s + 1) * (s2 + 2 * s + 1) = s4 + 4 * s3 + 6 * s2 + 4 * s + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have a1 : s2 * (2 * s) = 2 * s3 := by rw [← Int.mul_assoc, Int.mul_comm s2 2, Int.mul_assoc, m_s2_s]
    have a2 : 2 * s * s2 = 2 * s3 := Int.mul_assoc 2 s s2
    have a3 : 2 * s * (2 * s) = 4 * s2 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 2, Int.mul_comm s 2, Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2]; rfl
    rw [a1, a2, a3]; omega
  have hR : ((s - 2) * (s - 2)) * (4 * s2 + 5 * s + 1) = 4 * s4 - 11 * s3 - 3 * s2 + 16 * s + 4 := by
    have sq2 : (s - 2) * (s - 2) = s2 - 4 * s + 4 := by
      simp only [s2, Int.sub_mul, Int.mul_sub]; omega
    rw [sq2]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_one]
    have b1 : s2 * (4 * s2) = 4 * s4 := by rw [← Int.mul_assoc, Int.mul_comm s2 4, Int.mul_assoc]
    have b2 : s2 * (5 * s) = 5 * s3 := by rw [← Int.mul_assoc, Int.mul_comm s2 5, Int.mul_assoc, m_s2_s]
    have b3 : 4 * s * (4 * s2) = 16 * s3 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 4, Int.mul_comm s 4, Int.mul_assoc 4 s s2, ← Int.mul_assoc 4 4]; rfl
    have b4 : 4 * s * (5 * s) = 20 * s2 := by
      rw [Int.mul_assoc, ← Int.mul_assoc s 5, Int.mul_comm s 5, Int.mul_assoc 5 s s, ← Int.mul_assoc 4 5]; rfl
    rw [b1, b2, b3, b4]; omega
  rw [hL, hR]; omega
