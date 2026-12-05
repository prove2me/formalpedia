-- Prove2me | Theorems.hex_3b.hex_aa.Thm_Kyprianou_Ch08_StageB_strict_ruin_upper_lag_payoff_converges
-- name    : Kyprianou.Ch08.StageB.strict_ruin_upper_lag_payoff_converges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:46:27.958779+00:00
-- url     : https://prove2.me/theorems/3baacc65-794f-5219-812b-da1685f7f9fa
-- title:
--   Discounted strict ruin payoffs converge under a uniformly vanishing reserve lag
-- statement:
--   Strict ruin times of uniformly vanishing upper reserve approximations approach the actual strict ruin time from the right. Right-continuity of the exact reserve then gives convergence of the full exponential overshoot payoff, including the time discount and the case of infinite ruin.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_10.hex_09.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_tendsto_of_uniform_lag
import Theorems.hex_0e.hex_78.Thm_Kyprianou_Ch08_StageB_discountedExpSample_tendsto_of_rightClock
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.strict_ruin_upper_lag_payoff_converges (U : ℝ≥0 → ℝ) (V : ℕ → ℝ≥0 → ℝ) (e : ℕ → ℝ)
    (q θ a : ℝ) (he : Tendsto e atTop (𝓝 0))
    (hL : ∀ n t, U t ≤ V n t) (hU : ∀ n t, V n t ≤ U t + e n)
    (hrc : ∀ t, ContinuousWithinAt U (Ici t) t) :
    let τ : ℝ≥0∞ := tauMinus (fun t (_ : Unit) => U t) 0 ()
    let σ : ℕ → ℝ≥0∞ := fun n => tauMinus (fun t (_ : Unit) => V n t) 0 ()
    let payoff := fun (f : ℝ≥0 → ℝ) (s : ℝ≥0∞) => if s = ⊤ then 0 else
      Real.exp (-q * (s.toNNReal : ℝ) - θ * (a - f s.toNNReal))
    Tendsto (fun n => payoff (V n) (σ n)) atTop (𝓝 (payoff U τ)) := by sorry
