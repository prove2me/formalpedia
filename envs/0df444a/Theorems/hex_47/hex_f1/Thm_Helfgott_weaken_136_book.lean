-- Prove2me | Theorems.hex_47.hex_f1.Thm_Helfgott_weaken_136_book
-- name    : Helfgott.weaken_136_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:04.413858+00:00
-- url     : https://prove2.me/theorems/47f1a58e-8320-54b9-9bc0-4b558c6f94f0
-- title:
--   Leaf premise for prop_12_2_4_book: weaken_136
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: weaken_136.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem weaken_136.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem weaken_136_book {G G' l L : ℝ} (hG' : 0 ≤ G') (hL : 0 < L + cE)
    (h : G ≤ (l + 1.36) / (L + cE) * G') : G ≤ (l + 2) / (L + cE) * G' := by sorry

end Helfgott
