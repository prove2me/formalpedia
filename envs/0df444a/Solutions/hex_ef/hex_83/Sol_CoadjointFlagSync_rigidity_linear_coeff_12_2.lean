-- Prove2me | solution 2 for CoadjointFlagSync.rigidity_linear_coeff_12
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:51:04.923469+00:00
-- url     : https://prove2.me/submissions/e3277cdf-2873-440a-a8ac-deb8eb2b77f2

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_9b.hex_74.Thm_CoadjointFlagSync_rigidity_core_identity

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 w13 w23 : Int) :
    8 * (w13 * (D1 + D2)) * (w23 * D2)
      - 4 * (w13 * w13 * (D1 + D2) * D2 + w23 * w23 * D2 * (D1 + D2))
      = -4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23)) :=
  rigidity_core_identity (D1 + D2) D2 w13 w23
