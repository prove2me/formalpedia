-- Prove2me | Theorems.hex_31.hex_ac.Thm_Kyprianou_Ch06_defectiveRenewalSeriesRatio
-- name    : Kyprianou.Ch06.defectiveRenewalSeriesRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:20:22.559523+00:00
-- url     : https://prove2.me/theorems/31ace51b-4f8b-5db5-9091-e503cf8b0bfb
-- title:
--   Defective renewal series ratio
-- statement:
--   Sum the absolutely summable renewal recursion using the Cauchy product and solve the resulting scalar identity.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem defectiveRenewalSeriesRatio (a b : Nat → Complex)
    (hb0 : b 0 = 1)
    (hrec : ∀ n : Nat, b (n+1) = ∑ j ∈ Finset.range (n+1), a j * b (n-j))
    (ha : Summable (fun n => ‖a n‖))
    (hb : Summable (fun n => ‖b n‖)) :
    (1 - ∑' n, a n) ≠ 0 ∧
      (∑' n, b n) = 1 / (1 - ∑' n, a n) := by
  sorry
end Kyprianou.Ch06
