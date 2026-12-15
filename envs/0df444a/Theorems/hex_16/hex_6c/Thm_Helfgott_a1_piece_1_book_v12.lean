-- Prove2me | Theorems.hex_16.hex_6c.Thm_Helfgott_a1_piece_1_book_v12
-- name    : Helfgott.a1_piece_1_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:40:43.794034+00:00
-- url     : https://prove2.me/theorems/166cb478-bb17-59b0-b5b8-1343ce2cf1ef
-- title:
--   a1_piece_1_book V12
-- statement:
--   a1_piece_1_book clean.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_1_book_v12 {L : ℝ} (haL : (16.4 : ℝ) ≤ L) (hLb : L ≤ 17.3) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
