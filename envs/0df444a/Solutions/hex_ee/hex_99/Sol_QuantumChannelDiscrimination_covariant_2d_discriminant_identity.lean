-- Prove2me | solution 1 for QuantumChannelDiscrimination.covariant_2d_discriminant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:07:41.990881+00:00
-- url     : https://prove2.me/submissions/d2adb927-cf33-4eb4-88a4-b7da9e767e96

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (c0 beta x H : Int) :
    (H * H) * ((c0 + beta) * (c0 + beta)) - 4 * (c0 * beta) * (H * H - x * x) =
      (H * H) * ((c0 - beta) * (c0 - beta)) + 4 * (c0 * beta) * (x * x) := by
  have h1 : (c0 + beta) * (c0 + beta) - (c0 - beta) * (c0 - beta) = 4 * (c0 * beta) := by
    have ha : (c0 + beta) * (c0 + beta) = c0 * c0 + 2 * (c0 * beta) + beta * beta := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm beta c0]
      have : c0 * beta + c0 * beta = 2 * (c0 * beta) := by rw [Int.two_mul]
      omega
    have hb : (c0 - beta) * (c0 - beta) = c0 * c0 - 2 * (c0 * beta) + beta * beta := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm beta c0]
      have : c0 * beta + c0 * beta = 2 * (c0 * beta) := by rw [Int.two_mul]
      omega
    rw [ha, hb]; omega
  have h2 : 4 * (c0 * beta) * (H * H - x * x) =
      4 * (c0 * beta) * (H * H) - 4 * (c0 * beta) * (x * x) := Int.mul_sub _ _ _
  have h3 : (H * H) * ((c0 + beta) * (c0 + beta)) - (H * H) * ((c0 - beta) * (c0 - beta)) =
      4 * (c0 * beta) * (H * H) := by
    rw [← Int.mul_sub, h1]; ac_rfl
  rw [h2]; omega
