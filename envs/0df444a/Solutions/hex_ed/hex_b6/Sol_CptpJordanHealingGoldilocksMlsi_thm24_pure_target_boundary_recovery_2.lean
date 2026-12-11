-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm24_pure_target_boundary_recovery
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:05:59.659319+00:00
-- url     : https://prove2.me/submissions/9135c2a6-71cb-47d7-97b6-082c87e4d463

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (q c d : Int) :
    (2 * q - q) * d = q * d ∧ q * d + (q - q) * c = q * d := by
  constructor <;> simp [Int.sub_mul, Int.two_mul]
