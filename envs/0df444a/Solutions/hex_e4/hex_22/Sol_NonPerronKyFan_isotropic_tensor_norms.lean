-- Prove2me | solution 1 for NonPerronKyFan.isotropic_tensor_norms
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:35:43.24069+00:00
-- url     : https://prove2.me/submissions/17832248-da1b-4c43-9697-2715e2290085

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution (k : Int) :
    (3 * k * k + 6 * k = 3 * k * (k + 2)) ∧
    (k * k + k * k + 2 * k = 2 * k * (k + 1)) ∧
    (4 * (4 * k * k) + (4 * k * k) + (4 * k * k)
      + 4 * (2 * k) + 4 * (2 * k) + 2 * (-(2 * k))
      = 12 * k * (2 * k + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_one, Int.mul_assoc 2 k k]; omega
  · rw [Int.mul_add, Int.mul_one]
    have h1 : 12 * k * (2 * k) = 24 * (k * k) := by
      rw [Int.mul_assoc 12 k (2 * k), ← Int.mul_assoc k 2 k, Int.mul_comm k 2,
          ← Int.mul_assoc 12 (2 * k) k, ← Int.mul_assoc 12 2 k]
      change 24 * k * k = 24 * (k * k)
      exact Int.mul_assoc 24 k k
    have h2 : 4 * k * k = 4 * (k * k) := Int.mul_assoc 4 k k
    rw [h1, h2]; omega
