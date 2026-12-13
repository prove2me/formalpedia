-- Prove2me | Theorems.hex_40.hex_94.Thm_Helfgott_typeII_a1_mainbound_book
-- name    : Helfgott.typeII_a1_mainbound_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T05:19:18.555189+00:00
-- url     : https://prove2.me/theorems/40946371-d25b-55ec-a083-db050907acd7
-- title:
--   Case (a1) main analytic bound: typeII norm <= (sqrt(12 F0 X0 B0)+SEC)(log T) * T^2 sqrt T, before the numeric inequality.
-- statement:
--   Case (a1) main analytic bound: typeII norm <= (sqrt(12 F0 X0 B0)+SEC)(log T) * T^2 sqrt T, before the numeric inequality.
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG27/TG29b/TG30d packages.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_2a.hex_6d.Def_TG29b
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace Helfgott

theorem typeII_a1_mainbound_book (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hqa : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ))
    (h16 : 16 * (q : ℝ) ≤ z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)) :
    ‖typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      (√(12 * a1F0 (Real.log (z ^ (1 / 3 : ℝ))) * a1X0 (Real.log (z ^ (1 / 3 : ℝ))) * a1B0 (Real.log (z ^ (1 / 3 : ℝ)))) + a1SEC (Real.log (z ^ (1 / 3 : ℝ)))) * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by sorry

end Helfgott
