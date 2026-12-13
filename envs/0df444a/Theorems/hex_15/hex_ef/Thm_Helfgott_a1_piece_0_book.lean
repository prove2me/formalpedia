-- Prove2me | Theorems.hex_15.hex_ef.Thm_Helfgott_a1_piece_0_book
-- name    : Helfgott.a1_piece_0_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:14:01.276448+00:00
-- url     : https://prove2.me/theorems/15ef58bd-b986-5509-b47a-a15fa5aa6776
-- title:
--   a1 numerical certificate piece 0 (15.6 <= L <= 16.4).
-- statement:
--   a1 numerical certificate piece 0 (15.6 <= L <= 16.4).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_0_book {L : ℝ} (haL : (15.6 : ℝ) ≤ L) (hLb : L ≤ 16.4) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
