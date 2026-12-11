-- Prove2me | solution 1 for DephasingAugmentedBsm.thm25_wf4_corridor_widening_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:10:36.259567+00:00
-- url     : https://prove2.me/submissions/cefd4d56-52d9-4f5a-8c2e-bf23fa198ac3

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution :
    -- (88 / 117) / (143 / 5112) = (88 * 5112) / (117 * 143) = 449856 / 16731 > 268 / 10
    268 * (117 * 143) < 10 * (88 * 5112) ∧
    10 * (88 * 5112) < 269 * (117 * 143) := by
  constructor <;> decide
