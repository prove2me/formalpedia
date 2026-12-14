-- Prove2me | Theorems.hex_32.hex_62.Thm_Helfgott_etaTwo_second_case_typeII_a2_book_v12
-- name    : Helfgott.etaTwo_second_case_typeII_a2_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:17:31.231336+00:00
-- url     : https://prove2.me/theorems/326294ed-fd4c-5663-8f45-2b5921311d19
-- title:
--   a2 wrap V12
-- statement:
--   a2 wrapper on V12.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_typeII_a2_book_v12 (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hqa : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ))
    (h16 : z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ) < 16 * (q : ℝ)) :
    ‖typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
