-- Prove2me | Theorems.hex_31.hex_5d.Thm_Kyprianou_Ch06_discountedDefectiveRenewalRatio
-- name    : Kyprianou.Ch06.discountedDefectiveRenewalRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:51:45.885884+00:00
-- url     : https://prove2.me/theorems/315d0e31-e462-55fa-9c16-930ab0d8e770
-- title:
--   Discounted defective renewal ratio
-- statement:
--   Geometrically discount bounded renewal coefficients and sum the absolutely convergent renewal equation.
-- source:
--   Kyprianou (2006), Exercise 6.9, solution pp. 334–336

import Theorems.hex_31.hex_ac.Thm_Kyprianou_Ch06_defectiveRenewalSeriesRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
open scoped BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem discountedDefectiveRenewalRatio (a b : Nat → Complex) (r : Real)
    (hr : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hb0 : b 0 = 1)
    (hrec : ∀ n : Nat, b (n+1) = ∑ j ∈ Finset.range (n+1), a j*b (n-j)) :
    (1 - ∑' n, (r : Complex)^(n+1)*a n) ≠ 0 ∧
      (∑' n, (r : Complex)^n*b n) = 1 / (1 - ∑' n, (r : Complex)^(n+1)*a n) := by
  sorry
end Kyprianou.Ch06
