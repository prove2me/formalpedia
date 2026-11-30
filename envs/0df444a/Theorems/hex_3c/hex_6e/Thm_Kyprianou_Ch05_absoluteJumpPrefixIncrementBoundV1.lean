-- Prove2me | Theorems.hex_3c.hex_6e.Thm_Kyprianou_Ch05_absoluteJumpPrefixIncrementBoundV1
-- name    : Kyprianou.Ch05.absoluteJumpPrefixIncrementBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:43:17.637802+00:00
-- url     : https://prove2.me/theorems/3c6e2194-b4e6-5c7f-88c0-27a0e3deae8a
-- title:
--   Absolute prefix sum controls signed prefix increments
-- statement:
--   Subtract the two summable prefixes and apply the triangle inequality for the resulting interval sum.
-- source:
--   Kyprianou (2006), Exercise 5.9; deterministic variation clock lemmas.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.absoluteJumpPrefixIncrementBoundV1
    {ι : Type} [LinearOrder ι] (j : ι → ℝ)
    (hj : Summable (fun i => |j i|))
    (u v : ι) (huv : u ≤ v) :
    |(∑' i, if i ≤ v then j i else 0) -
      (∑' i, if i ≤ u then j i else 0)| ≤
      (∑' i, if i ≤ v then |j i| else 0) -
      (∑' i, if i ≤ u then |j i| else 0) := by sorry
