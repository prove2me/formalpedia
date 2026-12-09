-- Prove2me | Theorems.hex_37.hex_1c.Thm_Renaud2019_Parisian_Bridges_m4GreedyGridClockLimit
-- name    : Renaud2019.Parisian.Bridges.m4GreedyGridClockLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:08:15.054059+00:00
-- url     : https://prove2.me/theorems/371c45e6-f387-5788-8c9f-add9ee1c0e2a
-- title:
--   The dyadic deferred funded payment clocks converge
-- statement:
--   At every lower paid level choose an affordable witness, take dyadic ceiling points into its right-continuity neighborhood, and bound the corresponding greedy clock.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Delay a monotone requested cumulative payment to a dyadic grid and
pay as much as the raw reserve funds at each node, without exceeding the
request. The strict cumulative payment clock converges at every financed
level when each preceding paid level has an affordable witness. -/

theorem Renaud2019.Parisian.Bridges.m4GreedyGridClockLimit (A R : ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hR : ∀ t, ContinuousWithinAt R (Ici t) t)
    (hFinance : ∀ t y, 0 ≤ y → y < A t → ∃ s ≤ t, y < A s ∧ y < R s) :
    let g (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
    let B (n : ℕ) : ℕ → ℝ := Nat.rec (max 0 (min (A 0) (R 0)))
      (fun k a => max a (min (A (g n (k+1))) (R (g n (k+1)))))
    (∀ n k, 0 ≤ B n k ∧ B n k ≤ A (g n k) ∧ min (A (g n k)) (R (g n k)) ≤ B n k) ∧
    ∀ y ≥ 0,
      Tendsto (fun n => ⨅ (k : ℕ) (_ : y < B n k), (g n k:ℝ≥0∞))
        atTop (𝓝 (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞))) := by sorry
