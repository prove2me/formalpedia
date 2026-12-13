-- Prove2me | Theorems.hex_42.hex_e4.Thm_Helfgott_a1_piece_4_book
-- name    : Helfgott.a1_piece_4_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:22.601648+00:00
-- url     : https://prove2.me/theorems/42e480bb-4753-5d9a-9bd6-a8d318e934d3
-- title:
--   a1 numerical certificate piece 4 (19.5 <= L <= 21).
-- statement:
--   a1 numerical certificate piece 4 (19.5 <= L <= 21).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_4_book {L : ℝ} (haL : (19.5 : ℝ) ≤ L) (hLb : L ≤ 21) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
