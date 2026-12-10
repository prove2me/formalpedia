-- Prove2me | Theorems.hex_06.hex_0f.Thm_Helfgott_checkC2_suffices_book
-- name    : Helfgott.checkC2_suffices_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:03.732594+00:00
-- url     : https://prove2.me/theorems/060f28b2-c402-570f-a1f4-6830080d875f
-- title:
--   Leaf premise for prop_12_2_4_book: checkC2_suffices
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: checkC2_suffices.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem checkC2_suffices.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem checkC2_suffices_book {Q Q₀ : ℝ} (hQ : 20000 * Q₀ ≤ Q) (hQ₀ : 1e5 ≤ Q₀)
    (hρ : Real.log Q₀ ≤ 0.6 * Real.log Q) {q : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs : 1 ≤ s)
    (hR : 1 ≤ Q₀ / (s * q))
    (hC : Phi2 q ⌊Q₀ / (s * q)⌋₊
      (max (Real.log q) (Real.log (1e5 / ((⌊Q₀ / (s * q)⌋₊ : ℝ) + 1)))) ≤ 0) :
    Gq q (Q₀ / (s * q)) ≤ (Real.log Q₀ + 2) / (Real.log Q + cE) * Gq q (Q / (s * q)) := by sorry

end Helfgott
