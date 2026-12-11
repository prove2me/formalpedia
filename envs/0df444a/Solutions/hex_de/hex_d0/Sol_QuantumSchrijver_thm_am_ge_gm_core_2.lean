-- Prove2me | solution 2 for QuantumSchrijver.thm_am_ge_gm_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:49:18.49405+00:00
-- url     : https://prove2.me/submissions/2eb05856-011d-4d79-9728-6cdb14212355

import Theorems.hex_52.hex_a9.Thm_QuantumSchrijver_sq_nonneg

open QuantumSchrijver

theorem solution (a b : Int) :
    4 * (a * b) ≤ (a + b) * (a + b) := by
  have h := sq_nonneg (a - b)
  have hid : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by
    have c1 : b * a = a * b := Int.mul_comm b a
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, c1]
    omega
  omega
