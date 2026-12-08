-- Prove2me | solution 3 for AvramDividend.Classical.avram_bv_residual10_finite_coordinate_event_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:36.240511+00:00
-- url     : https://prove2.me/submissions/2ddbaa3d-8c7b-44a5-8e2f-b0fa6d6ea7b1

import Mathlib

open MeasureTheory Set
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (n : ℕ) (a : Ω → ℕ → ℝ)
    (ha : ∀ i, Measurable (fun ω => a ω i)) (K : ℝ) :
    MeasurableSet {ω : Ω | ∀ i ∈ Finset.range (n + 1), abs (a ω i) ≤ K} := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
