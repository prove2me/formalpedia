-- Prove2me | solution 2 for QuantumMarginalMonogamy.higuchi_sudbery_quadratic_deficit_small_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:06:11.127977+00:00
-- url     : https://prove2.me/submissions/1e8ec944-81e3-4b44-82fb-dcbb06f49ac6

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (s lamK S T2 : Int)
    (hpoly : lamK ≤ S) (hS_half : 2 * S ≤ s) :
    4 * (s * S - T2) - 4 * lamK * (s - lamK)
      = 4 * (S ^ 2 - T2) + 4 * (S - lamK) * (s - S - lamK) ∧
    4 * (S ^ 2 - T2) ≤ 4 * (s * S - T2) - 4 * lamK * (s - lamK) := by
  have hid :
      4 * (s * S - T2) - 4 * lamK * (s - lamK)
        = 4 * (S ^ 2 - T2) + 4 * (S - lamK) * (s - S - lamK) := by
    grind
  have hprod : 0 ≤ (S - lamK) * (s - S - lamK) :=
    Int.mul_nonneg (by omega) (by omega)
  have hassoc : 4 * (S - lamK) * (s - S - lamK) = 4 * ((S - lamK) * (s - S - lamK)) := by grind
  exact ⟨hid, by omega⟩
