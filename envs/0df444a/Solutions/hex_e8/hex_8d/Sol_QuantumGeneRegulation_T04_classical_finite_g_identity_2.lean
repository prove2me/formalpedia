-- Prove2me | solution 2 for QuantumGeneRegulation.T04_classical_finite_g_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:03:30.269263+00:00
-- url     : https://prove2.me/submissions/a14d488c-7a1d-450e-bfbe-27bed440da58

theorem solution (a s : Int) :
    (a + 1) * (a + s * s) - a * ((1 + s) * (1 + s)) = (a - s) * (a - s) := by
  have h1 : (a + 1) * (a + s * s) = a * a + a * (s * s) + a + s * s := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul]
    omega
  have h2 : a * ((1 + s) * (1 + s)) = a + 2 * (a * s) + a * (s * s) := by
    have sq1 : (1 + s) * (1 + s) = 1 + 2 * s + s * s := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    rw [sq1]
    simp only [Int.mul_add, Int.mul_one]
    have e1 : a * (2 * s) = 2 * (a * s) := by rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    rw [e1]
  have h3 : (a - s) * (a - s) = a * a - 2 * (a * s) + s * s := by
    simp only [Int.sub_mul, Int.mul_sub]
    have ec : s * a = a * s := Int.mul_comm s a
    omega
  rw [h1, h2, h3]
  omega
