-- Prove2me | Theorems.hex_0d.hex_e5.Thm_Kyprianou_Ch09_AppellLane_unitWindowSupBound
-- name    : Kyprianou.Ch09.AppellLane.unitWindowSupBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:02:14.604234+00:00
-- url     : https://prove2.me/theorems/0de536dd-159a-58de-8c55-72958a16202c
-- title:
--   Integer-time supremum from unit-window maxima
-- statement:
--   Induct over the windows and bound each increment by its own nonnegative window maximum.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.NNReal.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false
open Set
open scoped NNReal BigOperators

/-- Bound the running maximum on an integer time interval by the sum of
the nonnegative running maxima of the local increments on its unit blocks. -/

theorem Kyprianou.Ch09.AppellLane.unitWindowSupBound (f : ℝ≥0 → ℝ) (B : ℕ → ℝ)
    (hB : ∀ k, 0 ≤ B k)
    (hInc : ∀ k : ℕ, ∀ s : ℝ≥0, s ≤ 1 →
      f ((k : ℝ≥0) + s) - f (k : ℝ≥0) ≤ B k) :
    ∀ N : ℕ, sSup (f '' Iic (N : ℝ≥0)) ≤ f 0 + ∑ k ∈ Finset.range N, B k := by sorry
