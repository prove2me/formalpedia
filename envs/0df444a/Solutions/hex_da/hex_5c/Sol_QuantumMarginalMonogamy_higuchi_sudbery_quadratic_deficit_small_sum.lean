-- Prove2me | solution 1 for QuantumMarginalMonogamy.higuchi_sudbery_quadratic_deficit_small_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T14:05:55.136703+00:00
-- url     : https://prove2.me/submissions/5576bab0-2f4f-4060-90c2-ec796a98e1f2

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (s lamK S T2 : Int)
    (hpoly : lamK ≤ S) (hS_half : 2 * S ≤ s) :
    4 * (s * S - T2) - 4 * lamK * (s - lamK)
      = 4 * (S ^ 2 - T2) + 4 * (S - lamK) * (s - S - lamK) ∧
    4 * (S ^ 2 - T2) ≤ 4 * (s * S - T2) - 4 * lamK * (s - lamK) := by
  refine ⟨by ring, ?_⟩
  have h1 : 0 ≤ S - lamK := by linarith
  have h2 : 0 ≤ s - S - lamK := by linarith
  nlinarith [mul_nonneg h1 h2]
