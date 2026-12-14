-- Prove2me | Theorems.hex_03.hex_e1.Thm_Helfgott_etaTwo_second_case_typeII_book_h8
-- name    : Helfgott.etaTwo_second_case_typeII_book_h8
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-14T13:58:21.798458+00:00
-- url     : https://prove2.me/theorems/03e1aa50-31a8-5d1c-aa90-3a4a94938470
-- title:
--   top typeII h6
-- statement:
--   Top typeII on HelfArc with theorem-node import.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_77.hex_57.Def_HelfNumericBase4
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs
open Helfgott

namespace Helfgott

theorem etaTwo_second_case_typeII_book_h8 (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
