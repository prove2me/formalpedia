-- Prove2me | solution 1 for QuantumSynapticPlasticity.sq_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:47:56.478051+00:00
-- url     : https://prove2.me/submissions/957f9fd5-c990-4083-92db-1687bb97d44a

import Theorems.hex_54.hex_84.Thm_QuantumSynapticPlasticity_two_mul_eq

open QuantumSynapticPlasticity

theorem solution (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x, two_mul_eq]
  omega
