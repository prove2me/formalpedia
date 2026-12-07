-- Prove2me | Theorems.hex_14.hex_51.Thm_Helfgott_hfun_scale_le_of_le_one_book
-- name    : Helfgott.hfun_scale_le_of_le_one_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T14:28:25.315482+00:00
-- url     : https://prove2.me/theorems/14513194-7005-50e7-9d7c-7d0b1f5ed072
-- title:
--   Scaling bound for h at Mellin scale w <= 1
-- statement:
--   Scaling bound for the level function h(z) = 0.276 z^{-1/6} (log z)^{3/2} + 1234 z^{-1/3} log z,
--   in the regime that matters for the eta_* level estimate: 0 < w <= 1 and both y and w y are at least e^9.
--   Then h(w y) <= h(y) / w. This is the w <= 1 branch of hfun_scale_le; the other branch requires antitonicity
--   of h and is not needed here, since the Mellin scale w0 = 670/n is at most 1.
-- source:
--   calr3/ternary-goldbach LinftyLevels.lean hfun_scale_le (w<=1 branch)

import Mathlib
import Definitions.hex_f0.hex_95.Def_Helfgott_GhatY
open Real Set MeasureTheory Filter Topology

namespace Helfgott

theorem hfun_scale_le_of_le_one_book {y w : ℝ} (hy : rexp 9 ≤ y) (hw : 0 < w)
    (hw1 : w ≤ 1) (hwy : rexp 9 ≤ w * y) :
    hfun (w * y) ≤ hfun y * (1 / w) := by sorry

end Helfgott
