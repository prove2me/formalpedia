-- Prove2me | solution 1 for QuantumChemotaxis.T18_asymmetric_classical_ceiling_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:02:33.359843+00:00
-- url     : https://prove2.me/submissions/f0951a65-6028-4570-b438-11810e02c915

theorem solution (Kp Kd : Int) :
    16 * ((Kp + Kd) * ((Kp + Kd) * (Kp + Kd))) - 108 * (Kp * (Kp * Kd)) =
    4 * (4 * Kp + Kd) * ((Kp - 2 * Kd) * (Kp - 2 * Kd)) := by
  have cub : (Kp + Kd) * ((Kp + Kd) * (Kp + Kd)) =
             Kp * (Kp * Kp) + 3 * (Kp * (Kp * Kd)) + 3 * (Kp * (Kd * Kd)) + Kd * (Kd * Kd) := by
    simp only [Int.add_mul, Int.mul_add]
    have a1 : Kd * Kp = Kp * Kd := Int.mul_comm Kd Kp
    have a2 : Kp * (Kd * Kp) = Kp * (Kp * Kd) := by rw [a1]
    have a3 : Kd * (Kp * Kp) = Kp * (Kp * Kd) := by rw [Int.mul_comm Kd (Kp * Kp), Int.mul_assoc]
    have a4 : Kd * (Kp * Kd) = Kp * (Kd * Kd) := by rw [← Int.mul_assoc, a1, Int.mul_assoc]
    have a5 : Kd * (Kd * Kp) = Kp * (Kd * Kd) := by rw [a1, a4]
    rw [a2, a3, a4, a5]
    omega
  have sq1 : (Kp - 2 * Kd) * (Kp - 2 * Kd) = Kp * Kp - 4 * (Kp * Kd) + 4 * (Kd * Kd) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have b1 : 2 * Kd * Kp = 2 * (Kp * Kd) := by rw [Int.mul_assoc, Int.mul_comm Kd Kp]
    have b2 : Kp * (2 * Kd) = 2 * (Kp * Kd) := by rw [← Int.mul_assoc, Int.mul_comm Kp 2, Int.mul_assoc]
    have b3 : 2 * Kd * (2 * Kd) = 4 * (Kd * Kd) := by
      rw [Int.mul_assoc, ← Int.mul_assoc Kd 2 Kd, Int.mul_comm Kd 2, Int.mul_assoc 2 Kd Kd, ← Int.mul_assoc 2 2]
      rfl
    rw [b1, b2, b3]
    omega
  rw [cub, sq1]
  have f1 : 4 * (4 * Kp + Kd) = 16 * Kp + 4 * Kd := by omega
  rw [f1]
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
  have c1 : 16 * Kp * (Kp * Kp) = 16 * (Kp * (Kp * Kp)) := Int.mul_assoc 16 Kp (Kp * Kp)
  have c2 : 16 * Kp * (4 * (Kp * Kd)) = 64 * (Kp * (Kp * Kd)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc Kp 4, Int.mul_comm Kp 4, Int.mul_assoc 4 Kp, ← Int.mul_assoc 16 4]
    rfl
  have c3 : 16 * Kp * (4 * (Kd * Kd)) = 64 * (Kp * (Kd * Kd)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc Kp 4, Int.mul_comm Kp 4, Int.mul_assoc 4 Kp, ← Int.mul_assoc 16 4]
    rfl
  have c4 : 4 * Kd * (Kp * Kp) = 4 * (Kp * (Kp * Kd)) := by
    rw [Int.mul_assoc, Int.mul_comm Kd (Kp * Kp), Int.mul_assoc]
  have c5 : 4 * Kd * (4 * (Kp * Kd)) = 16 * (Kp * (Kd * Kd)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc Kd 4, Int.mul_comm Kd 4, Int.mul_assoc 4 Kd,
        ← Int.mul_assoc 4 4, ← Int.mul_assoc Kd Kp Kd, Int.mul_comm Kd Kp, Int.mul_assoc Kp Kd Kd]
    rfl
  have c6 : 4 * Kd * (4 * (Kd * Kd)) = 16 * (Kd * (Kd * Kd)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc Kd 4, Int.mul_comm Kd 4, Int.mul_assoc 4 Kd, ← Int.mul_assoc 4 4]
    rfl
  rw [c1, c2, c3, c4, c5, c6]
  omega
