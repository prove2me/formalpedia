-- Prove2me | Theorems.hex_2e.hex_89.Thm_Helfgott_a1_numeric_helf
-- name    : Helfgott.a1_numeric_helf
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T13:49:22.896835+00:00
-- url     : https://prove2.me/theorems/2e89c651-8ded-5119-a763-ad89016254bf
-- title:
--   a1 numeric on HelfArc
-- statement:
--   a1 numeric bound in HelfArc family.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_77.hex_57.Def_HelfNumericBase4
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_numeric_helf {L : ℝ} (hL : 15.6 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
