-- Prove2me | Theorems.hex_32.hex_15.Thm_Helfgott_a1_piece_1_book
-- name    : Helfgott.a1_piece_1_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:20.726359+00:00
-- url     : https://prove2.me/theorems/3215d886-7661-52af-b5dc-ba36e3b4021d
-- title:
--   a1 numerical certificate piece 1 (16.4 <= L <= 17.3).
-- statement:
--   a1 numerical certificate piece 1 (16.4 <= L <= 17.3).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_1_book {L : ℝ} (haL : (16.4 : ℝ) ≤ L) (hLb : L ≤ 17.3) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
