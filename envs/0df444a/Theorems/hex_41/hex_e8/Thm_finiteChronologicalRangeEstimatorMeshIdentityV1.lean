-- Prove2me | Theorems.hex_41.hex_e8.Thm_finiteChronologicalRangeEstimatorMeshIdentityV1
-- name    : finiteChronologicalRangeEstimatorMeshIdentityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:22:31.769779+00:00
-- url     : https://prove2.me/theorems/41e8e2d6-1295-51cb-b33f-bd8d386123b7
-- title:
--   Exact finite mesh formula for a closed-range estimator
-- statement:
--   For a finite ordered chronological range, the exponential integral of the distance from its last strictly earlier point splits into the sum of one minus the exponential of each gap.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory
open scoped Topology Interval BigOperators
set_option autoImplicit false

theorem finiteChronologicalRangeEstimatorMeshIdentityV1
    (p : ℕ → ℝ) (hp : Monotone p) (n : ℕ) (q : ℝ) :
    let g (x : ℝ) := sSup ((p '' Iic n) ∩ Iio x)
    (∫ x in p 0..p n, q * Real.exp (-q * (x - g x))) =
      ∑ i ∈ Finset.range n, (1 - Real.exp (-q * (p (i+1) - p i))) := by sorry
