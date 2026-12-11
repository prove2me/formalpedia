-- Prove2me | solution 1 for QuantumIonChannels.T07_viete_cubic_rational_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:16:03.871462+00:00
-- url     : https://prove2.me/submissions/a8817202-3760-40e8-aade-07b7a264afe7

theorem solution (t W : Int) :
    let d := 3 * (t * t) - 1
    let e := W * t * (3 - t * t)
    let v := -(t * W)
    d * (v * v * v) - 3 * e * (v * v) - 3 * d * (W * W) * v + e * (W * W) = 0 := by
  intro d e v
  dsimp only [d, e, v]
  -- Expand everything in terms of canonical monomials t^k * W^3 via simp + omega
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  -- Normalize every product of 3 W's and k t's to c * (t^k * W^3)
  have p_t5 : 3 * (t * t) * (t * W * (t * W) * (t * W)) = 3 * (t * (t * (t * (t * (t * (W * (W * W))))))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p_t3a : t * W * (t * W) * (t * W) = t * (t * (t * (W * (W * W)))) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have p_t3b : 3 * (W * t * 3) * (t * W * (t * W)) = 9 * (t * (t * (t * (W * (W * W))))) := by
    have h9 : (3 : Int) * 3 = 9 := rfl
    calc 3 * (W * t * 3) * (t * W * (t * W))
        = (3 * 3) * (t * (t * (t * (W * (W * W))))) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 9 * (t * (t * (t * (W * (W * W))))) := by rw [h9]
  have p_t5b : 3 * (W * t * (t * t)) * (t * W * (t * W)) = 3 * (t * (t * (t * (t * (t * (W * (W * W))))))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p_t3c : 3 * (3 * (t * t)) * (W * W) * (t * W) = 9 * (t * (t * (t * (W * (W * W))))) := by
    have h9 : (3 : Int) * 3 = 9 := rfl
    calc 3 * (3 * (t * t)) * (W * W) * (t * W)
        = (3 * 3) * (t * (t * (t * (W * (W * W))))) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 9 * (t * (t * (t * (W * (W * W))))) := by rw [h9]
  have p_t1a : 3 * (W * W) * (t * W) = 3 * (t * (W * (W * W))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p_t1b : W * t * 3 * (W * W) = 3 * (t * (W * (W * W))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p_t3d : W * t * (t * t) * (W * W) = t * (t * (t * (W * (W * W)))) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [p_t5, p_t3a, p_t3b, p_t5b, p_t3c, p_t1a, p_t1b, p_t3d]
  omega
