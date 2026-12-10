-- Prove2me | Theorems.hex_41.hex_e8.Thm_Helfgott_ramare_const_bounds_book_v2
-- name    : Helfgott.ramare_const_bounds_book_v2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T02:43:38.23432+00:00
-- url     : https://prove2.me/theorems/41e82218-eec3-59e0-b20e-8264d98d68d8
-- title:
--   Explicit Ramare constant c_E lies in [1.3325822, 1.3325823]
-- statement:
--   Bounds for the explicit Ramare constant c_E = gamma + sum_p log p/(p(p-1)): 1.3325822 <= c_E <= 1.3325823. This isolates the numerical evaluation in RamareNum from the analytic error bound.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem ramare_const_bounds_book_v2 :
    (1.3325822 : ℝ) ≤ Real.eulerMascheroniConstant + (∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) else 0) ∧ Real.eulerMascheroniConstant + (∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) else 0) ≤ 1.3325823 := by sorry

end Helfgott
