-- Prove2me | Theorems.hex_0e.hex_78.Thm_Kyprianou_Ch08_StageB_discountedExpSample_tendsto_of_rightClock
-- name    : Kyprianou.Ch08.StageB.discountedExpSample_tendsto_of_rightClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:20:26.269685+00:00
-- url     : https://prove2.me/theorems/0e78adce-32b3-5fb0-98a8-6d771ddefd52
-- title:
--   Right-approaching finite clocks preserve discounted exponential rewards
-- statement:
--   Let nonnegative extended-valued clocks converge to a finite sample time, and suppose they eventually lie at or to its right. For a path that is continuous from the right at this time, the discounted exponential reward sampled at these clocks converges to the discounted exponential reward at the limit time. Values at infinite clock entries are assigned zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

open Filter Set
open scoped Topology NNReal ENNReal


/-- Discounted exponential path rewards sampled at clocks approaching a finite
time from the right converge to the reward at that time. An infinite entry
has payoff zero, and convergence to a finite clock makes such entries eventually absent. -/

theorem Kyprianou.Ch08.StageB.discountedExpSample_tendsto_of_rightClock {ι : Type*} (L : Filter ι) (clock : ι → ℝ≥0∞)
    (Y : ℝ≥0 → ℝ) (t : ℝ≥0) (q θ : ℝ)
    (hrc : ContinuousWithinAt Y (Ici t) t)
    (hclock : Tendsto clock L (𝓝 (t : ℝ≥0∞)))
    (hge : ∀ᶠ n in L, (t : ℝ≥0∞) ≤ clock n) :
    Tendsto (fun n => if clock n = ⊤ then 0 else
      Real.exp (-q * ((clock n).toNNReal : ℝ) - θ * Y (clock n).toNNReal)) L
      (𝓝 (Real.exp (-q * (t : ℝ) - θ * Y t))) := by sorry
