-- Prove2me | solution 1 for QuantumAllostery.T04_equilibrium_variance_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:14:03.500499+00:00
-- url     : https://prove2.me/submissions/775e28f5-8cdf-46e1-9537-57656027a2ef

import Theorems.hex_2a.hex_78.Thm_QuantumAllostery_sq_nonneg_int

open QuantumAllostery

theorem solution (m N : Int) :
    4 * (m * (N - m)) ≤ N * N := by
  have hsq : 0 ≤ (N - 2 * m) * (N - 2 * m) := sq_nonneg_int (N - 2 * m)
  have hid : N * N - 4 * (m * (N - m)) = (N - 2 * m) * (N - 2 * m) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have a1 : N * (2 * m) = 2 * (m * N) := by ac_rfl
    have a2 : 2 * m * N = 2 * (m * N) := by ac_rfl
    have a3 : 2 * m * (2 * m) = 4 * (m * m) := by ac_rfl
    rw [a1, a2, a3]
    omega
  omega
