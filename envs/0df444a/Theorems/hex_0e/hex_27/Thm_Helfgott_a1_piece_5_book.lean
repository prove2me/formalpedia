-- Prove2me | Theorems.hex_0e.hex_27.Thm_Helfgott_a1_piece_5_book
-- name    : Helfgott.a1_piece_5_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:23.170108+00:00
-- url     : https://prove2.me/theorems/0e27cd3d-2cef-51e5-a9ee-6a50b84580e9
-- title:
--   a1 numerical certificate piece 5 (21 <= L <= 23).
-- statement:
--   a1 numerical certificate piece 5 (21 <= L <= 23).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_5_book {L : ℝ} (haL : (21 : ℝ) ≤ L) (hLb : L ≤ 23) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
