-- Prove2me | Theorems.hex_20.hex_0c.Thm_Helfgott_b_piece_3_book
-- name    : Helfgott.b_piece_3_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:30.835728+00:00
-- url     : https://prove2.me/theorems/200cd144-4893-50de-b9a7-6505330fb0d9
-- title:
--   b numerical certificate piece 3 (21 <= L <= 25).
-- statement:
--   b numerical certificate piece 3 (21 <= L <= 25).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem b_piece_3_book {L : ℝ} (haL : (21 : ℝ) ≤ L) (hLb : L ≤ 25) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
