-- Prove2me | solution 1 for DephasingAugmentedBsm.thm07_lsigma_entangled_witness_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:05:41.173858+00:00
-- url     : https://prove2.me/submissions/6896005c-a493-4c07-8e9d-51b14b61b71d

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (Sig kap : Int) :
    (3 - 2 * kap) * (Sig - 1) + (1 - 2 * kap) * (Sig - 1) ^ 2 =
    (Sig - 1) * (Sig + 2 - 2 * Sig * kap) := by
  grind
