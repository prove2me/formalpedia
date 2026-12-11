-- Prove2me | solution 2 for QuantumIonChannels.T26_optimal_dephasing_subthreshold_current
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:21:04.061975+00:00
-- url     : https://prove2.me/submissions/ca00252b-dbfb-4134-9813-70358a93691a

theorem solution (A y Vabs : Int) :
    Vabs * (A * A + A * y + Vabs * Vabs) - A * (2 * (Vabs * Vabs) + Vabs * y)
    = Vabs * ((A - Vabs) * (A - Vabs)) := by
  simp only [Int.mul_add, Int.sub_mul, Int.mul_sub]
  have p1 : Vabs * (A * y) = A * (Vabs * y) := by simp only [Int.mul_left_comm, Int.mul_comm]
  have p2 : A * (2 * (Vabs * Vabs)) = 2 * (A * (Vabs * Vabs)) := by simp only [Int.mul_assoc, Int.mul_comm]
  have p3 : Vabs * (A * Vabs) = A * (Vabs * Vabs) := by simp only [Int.mul_left_comm]
  have p4 : Vabs * (Vabs * A) = A * (Vabs * Vabs) := by simp only [Int.mul_left_comm, Int.mul_comm]
  rw [p1, p2, p3, p4]
  omega
