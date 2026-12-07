-- Prove2me | Theorems.hex_46.hex_30.Thm_Kyprianou_Ch10_Exercise102Repair_strict_exit_exhaustion_by_upper_observations
-- name    : Kyprianou.Ch10.Exercise102Repair.strict_exit_exhaustion_by_upper_observations
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:01:20.917486+00:00
-- url     : https://prove2.me/theorems/46309de7-6969-569c-91af-8e82d4818710
-- title:
--   Decreasing upper observations exhaust the lower-first exit event
-- statement:
--   At each observation impose no earlier upper exit and no overshoot at observation. The sets increase and recover precisely lower passage before upper passage.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Exercise102Repair.strict_exit_exhaustion_by_upper_observations
    {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (z : ℝ) (L : Ω → ℝ≥0∞)
    (s : ℕ → Ω → ℝ≥0)
    (hanti : ∀ w, Antitone (fun n => s n w))
    (hGt : ∀ n w, L w ≠ ⊤ → L w < (s n w : ℝ≥0∞))
    (hLim : ∀ w, L w ≠ ⊤ → Tendsto (fun n => s n w) atTop (nhds (L w).toNNReal)) :
    let U : Ω → ℝ≥0∞ := fun w =>
      sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ z < Z t.toNNReal w}
    let A : ℕ → Set Ω := fun n =>
      {w | L w ≠ ⊤ ∧ (s n w : ℝ≥0∞) ≤ U w ∧ Z (s n w) w ≤ z}
    Monotone A ∧ ⋃ n, A n = {w | L w < U w} := by sorry
