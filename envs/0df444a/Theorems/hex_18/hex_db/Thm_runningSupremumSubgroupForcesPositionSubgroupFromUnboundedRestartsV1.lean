-- Prove2me | Theorems.hex_18.hex_db.Thm_runningSupremumSubgroupForcesPositionSubgroupFromUnboundedRestartsV1
-- name    : runningSupremumSubgroupForcesPositionSubgroupFromUnboundedRestartsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:40:39.832498+00:00
-- url     : https://prove2.me/theorems/18dbc0eb-48ae-547e-a87f-26fc5edd530a
-- title:
--   A lattice future maximum and total maximum force lattice positions
-- statement:
--   Independence gives a positive chance that a future maximum overtakes any bounded drawdown. On that event the difference of two subgroup-valued maxima is the current position.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem runningSupremumSubgroupForcesPositionSubgroupFromUnboundedRestartsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (G : AddSubgroup ℝ) (hG : MeasurableSet (G : Set ℝ))
    (A B : Ω → ℝ) (Y : ℕ → Ω → ℝ)
    (hInd : ∀ n, IndepFun (fun w => (A w,B w)) (Y n) P)
    (hYo : ∀ R : ℝ, ∃ n, 0 < P {w | R < Y n w})
    (hGood : ∀ n, ∀ᵐ w ∂P, Y n w ∈ G ∧ max (A w) (B w + Y n w) ∈ G) :
    ∀ᵐ w ∂P, B w ∈ G := by sorry
