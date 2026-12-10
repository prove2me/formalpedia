-- Prove2me | solution 2 for KloostermanWignerMagic.weil_origin_boundary_p3_p7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:47:13.599088+00:00
-- url     : https://prove2.me/submissions/d7a53181-ee4c-43ae-9375-399bde3b2489

import Mathlib.Tactic

theorem solution :
    4 * 3 > (3 - 1) * (3 - 1) ∧ 4 * 7 < (7 - 1) * (7 - 1) := by
  norm_num
