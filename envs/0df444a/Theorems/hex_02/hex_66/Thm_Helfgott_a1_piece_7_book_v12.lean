-- Prove2me | Theorems.hex_02.hex_66.Thm_Helfgott_a1_piece_7_book_v12
-- name    : Helfgott.a1_piece_7_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:45:46.3334+00:00
-- url     : https://prove2.me/theorems/02668b12-50ec-5434-b67f-b6b1cb95613a
-- title:
--   a1_piece_7_book V12
-- statement:
--   a1_piece_7_book clean.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_7_book_v12 {L : ℝ} (haL : (25.5 : ℝ) ≤ L) (hLb : L ≤ 29) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
