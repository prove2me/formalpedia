-- Prove2me | solution 1 for CoadjointFlagSync.rigidity_linear_coeff_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:42:02.908061+00:00
-- url     : https://prove2.me/submissions/c5608a6e-e08d-4fd2-bb52-f4a0e916a5b2

import Mathlib

theorem solution (D1 D2 w13 w23 : Int) :
    8 * (w13 * (D1 + D2)) * (w23 * D2)
      - 4 * (w13 * w13 * (D1 + D2) * D2 + w23 * w23 * D2 * (D1 + D2))
      = -4 * D2 * (D1 + D2) * ((w13 - w23) * (w13 - w23)) := by ring
