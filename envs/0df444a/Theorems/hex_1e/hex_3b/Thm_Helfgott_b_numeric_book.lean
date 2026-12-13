-- Prove2me | Theorems.hex_1e.hex_3b.Thm_Helfgott_b_numeric_book
-- name    : Helfgott.b_numeric_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:34.626586+00:00
-- url     : https://prove2.me/theorems/1e3bb462-2898-59da-bc7f-add8f04c96e7
-- title:
--   b master numerical inequality, split into interval pieces.
-- statement:
--   b master numerical inequality, split into interval pieces.
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem b_numeric_book {L : ℝ} (hL : 15.6 ≤ L) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
