-- Prove2me | Theorems.hex_08.hex_18.Thm_Kyprianou_Ch07_Bridges_fellerTruncatedRatiosPointwiseBounds
-- name    : Kyprianou.Ch07.Bridges.fellerTruncatedRatiosPointwiseBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:10:26.515993+00:00
-- url     : https://prove2.me/theorems/0818b02b-d719-5fe2-9aa4-982dbed44ac9
-- title:
--   Feller pointwise truncated ratio and square-series bounds
-- statement:
--   Let m be the first index at which a_m reaches x. Earlier truncations vanish; later normalised truncated terms are bounded by (m+1)/(n+1) because a_n/(n+1) is nondecreasing. The count of earlier exceedances bounds m. The squared ratios sum to at most 2(m+1) by the reciprocal-square tail estimate.
-- source:
--   Feller (1946), generalised strong law; pointwise truncation estimates.

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.fellerTruncatedRatiosPointwiseBounds (a : Nat → Real) (ha : ∀ n, 0 < a n)
    (hr : Monotone (fun n => a n / ((n:Real)+1)))
    (hat : Tendsto a atTop atTop) (x : Real) (hx : 0 ≤ x) :
    let f (n : Nat) := if x ≤ a n then x/a n else 0
    let C : ENNReal := 1+∑' n, (if a n < x then 1 else 0)
    (∀ n : Nat, ENNReal.ofReal (((n:Real)+1)*f n) ≤ C) ∧
    (∑' n : Nat, ENNReal.ofReal ((f n)^2)) ≤ 2*C := by
  sorry
