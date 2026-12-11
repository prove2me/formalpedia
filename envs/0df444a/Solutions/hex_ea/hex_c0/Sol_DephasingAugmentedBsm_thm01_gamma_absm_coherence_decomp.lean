-- Prove2me | solution 1 for DephasingAugmentedBsm.thm01_gamma_absm_coherence_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:04:00.751015+00:00
-- url     : https://prove2.me/submissions/b58ae3b0-781f-49a4-87fc-4b50aadacfd1

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (rw rm dw gw gm kap : Int) :
    let psi := rm + gm * (gm + 2 * gw + 2 * dw - 2 * kap)
    let phi := rw + gw * (gw + 2 * dw - 2 * kap)
    psi + phi = (gw + gm) ^ 2 + 2 * (gw + gm) * dw + rw + rm - 2 * kap * (gw + gm) ∧
    phi = gw ^ 2 + 2 * gw * dw + rw - 2 * kap * gw := by
  constructor <;> grind
