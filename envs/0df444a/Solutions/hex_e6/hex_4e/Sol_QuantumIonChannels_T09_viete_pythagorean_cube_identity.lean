-- Prove2me | solution 1 for QuantumIonChannels.T09_viete_pythagorean_cube_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:16:37.38079+00:00
-- url     : https://prove2.me/submissions/d8fe1d1a-fab2-48d4-982d-c9b05c7f070b

theorem solution (t : Int) :
    let d := 3 * (t * t) - 1
    let e := t * (3 - t * t)
    d * d + e * e = (t * t + 1) * (t * t + 1) * (t * t + 1) := by
  intro d e
  dsimp only [d, e]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  have h9 : (3 : Int) * 3 = 9 := rfl
  have p1 : 3 * (t * t) * (3 * (t * t)) = 9 * (t * (t * (t * t))) := by
    calc 3 * (t * t) * (3 * (t * t)) = (3 * 3) * (t * (t * (t * t))) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 9 * (t * (t * (t * t))) := by rw [h9]
  have p2 : t * 3 * (t * 3) = 9 * (t * t) := by
    calc t * 3 * (t * 3) = (3 * 3) * (t * t) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 9 * (t * t) := by rw [h9]
  have p3 : t * 3 * (t * (t * t)) = 3 * (t * (t * (t * t))) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p4 : t * (t * t) * (t * 3) = 3 * (t * (t * (t * t))) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p5 : t * (t * t) * (t * (t * t)) = t * (t * (t * (t * (t * t)))) := by simp only [Int.mul_left_comm, Int.mul_comm]
  have p6 : t * t * (t * t) * (t * t) = t * (t * (t * (t * (t * t)))) := by simp only [Int.mul_assoc]
  have p7 : t * t * (t * t) = t * (t * (t * t)) := by simp only [Int.mul_assoc]
  rw [p1, p2, p3, p4, p5, p6, p7]
  omega
