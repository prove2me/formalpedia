-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm24_pure_target_boundary_recovery
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:05:49.255567+00:00
-- url     : https://prove2.me/submissions/547c8bd8-bbd5-4f9f-8ccd-4e8a61940ac3

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (q c d : Int) :
    (2 * q - q) * d = q * d ∧ q * d + (q - q) * c = q * d := by
  grind
