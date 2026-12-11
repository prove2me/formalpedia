-- Prove2me | solution 2 for QuantumSchrijver.thm_q3_rank2_cubic_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:49:29.927945+00:00
-- url     : https://prove2.me/submissions/8c1865d2-7e50-4ae1-a918-86e155990bf7

theorem solution (s S : Int) :
    S * (S * S) - 3 * (S * (s * s)) - 2 * (s * (s * s)) =
      (S - 2 * s) * ((S + s) * (S + s)) := by
  have c1 : s * S = S * s := Int.mul_comm s S
  have h1 : (S + s) * (S + s) = S * S + 2 * (S * s) + s * s := by
    simp only [Int.add_mul, Int.mul_add, c1]; omega
  have h2 : S * (2 * (S * s)) = 2 * (S * (S * s)) := Int.mul_left_comm S 2 (S * s)
  have h3 : (2 * s) * (S * S) = 2 * (S * (S * s)) := by
    rw [Int.mul_assoc 2 s (S * S), Int.mul_comm s (S * S), Int.mul_assoc S S s]
  have h4 : (2 * s) * (2 * (S * s)) = 4 * (S * (s * s)) := by
    rw [Int.mul_assoc 2 s (2 * (S * s)), Int.mul_left_comm s 2 (S * s),
        ← Int.mul_assoc 2 2 _, Int.mul_left_comm s S s]
    omega
  have h5 : (2 * s) * (s * s) = 2 * (s * (s * s)) := Int.mul_assoc 2 s (s * s)
  rw [h1, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, h2, h3, h4, h5]
  omega
