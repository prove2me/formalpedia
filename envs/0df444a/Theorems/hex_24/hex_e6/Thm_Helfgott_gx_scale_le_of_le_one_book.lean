-- Prove2me | Theorems.hex_24.hex_e6.Thm_Helfgott_gx_scale_le_of_le_one_book
-- name    : Helfgott.gx_scale_le_of_le_one_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T14:32:31.379039+00:00
-- url     : https://prove2.me/theorems/24e61bf1-e3cb-50d4-b997-07dc5c813f4c
-- title:
--   Scaling of level majorant g at Mellin scale w <= 1
-- statement:
--   Scaling of the level majorant g_x(r) at Mellin scale w <= 1: for 0 < w <= 1, with 670 <= w n and n <= y^{1/3}/6, one has g_{w y}(w n) <= g_y(n) / w. This is the multiplicative scaling input used when the eta_* level envelope is pulled back from level w y to level y.
-- source:
--   calr3/ternary-goldbach LinftyLevels.lean gx_scale_le_of_le_one + deps

import Mathlib
import Definitions.hex_f0.hex_95.Def_Helfgott_GhatY
open Real Set MeasureTheory Filter Topology

namespace Helfgott

theorem gx_scale_le_of_le_one_book {y n w : ℝ} (hy : 0 < y) (hw : 0 < w) (hw1 : w ≤ 1)
    (hn : 670 ≤ w * n) (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gx (w * y) (w * n) ≤ gx y n / w := by sorry

end Helfgott
