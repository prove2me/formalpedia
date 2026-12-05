-- Prove2me | Theorems.hex_10.hex_09.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_tendsto_of_uniform_lag
-- name    : Kyprianou.Ch08.StageB.strict_ruin_clock_tendsto_of_uniform_lag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:44:22.846071+00:00
-- url     : https://prove2.me/theorems/10090223-6598-582e-8496-c8a73641df62
-- title:
--   Strict ruin clocks converge from above under a uniformly vanishing reserve lag
-- statement:
--   If approximate reserves at all times lie between the exact path and that path plus a vanishing deterministic lag, their strict ruin times are at least the exact ruin time and converge to it in the extended nonnegative half-line. The result includes infinite ruin times and does not assume boundary hitting times are attained.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.strict_ruin_clock_tendsto_of_uniform_lag (U : ℝ≥0 → ℝ) (V : ℕ → ℝ≥0 → ℝ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hL : ∀ n t, U t ≤ V n t) (hU : ∀ n t, V n t ≤ U t + e n) :
    let τ : ℝ≥0∞ := tauMinus (fun t (_ : Unit) => U t) 0 ()
    let σ : ℕ → ℝ≥0∞ := fun n => (tauMinus (fun t (_ : Unit) => V n t) 0 () : ℝ≥0∞)
    (∀ n, τ ≤ σ n) ∧ Tendsto σ atTop (nhds (X := ℝ≥0∞) τ) := by sorry
