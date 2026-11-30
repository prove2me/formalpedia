-- Prove2me | Theorems.hex_2d.hex_0b.Thm_Kyprianou_Ch06_Bridges_completedEpochNearMaximumThresholdsV2
-- name    : Kyprianou.Ch06.Bridges.completedEpochNearMaximumThresholdsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:27:32.213789+00:00
-- url     : https://prove2.me/theorems/2d0b83af-1d69-5d6f-acfe-c86634c91eaa
-- title:
--   Completed maximum epoch as infimum of near-maximum epochs
-- statement:
--   The last completed maximum epoch is the infimum of the suprema of the physical epochs exceeding the maximum minus a decreasing positive tolerance.
-- source:
--   Kyprianou (2006), Theorem 6.16(i)

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
open Set
open scoped NNReal
set_option autoImplicit false

/-- The last completed maximum epoch is the decreasing limit of the last
near-maximal epochs, even when the supremum occurs only at a left limit. -/
theorem Kyprianou.Ch06.Bridges.completedEpochNearMaximumThresholdsV2 (X : NNReal → Real) (e : NNReal) (high : Real)
    (hne : ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧ high - eps < X u) :
    let S := {r : NNReal | r ≤ e ∧ ∀ eps : Real, 0 < eps → ∃ u : NNReal,
      u ≤ e ∧ |(u : Real) - (r : Real)| < eps ∧ high - eps < X u}
    let A := fun n : Nat => {v : Real | ∃ u : NNReal, (u : Real) = v ∧
      u ≤ e ∧ high - 1 / ((n : Real) + 1) < X u}
    ((sSup S : NNReal) : Real) = ⨅ n : Nat, sSup (A n) := by
  sorry
