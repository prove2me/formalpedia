-- Prove2me | Theorems.hex_2b.hex_ac.Thm_Kyprianou_Ch08_StageB_rightContinuousBoundFromDenseSamplesAndTerminalV1
-- name    : Kyprianou.Ch08.StageB.rightContinuousBoundFromDenseSamplesAndTerminalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:05.862573+00:00
-- url     : https://prove2.me/theorems/2bac3093-b308-5ba9-b795-bb502b2ff89e
-- title:
--   A right-continuous bound on a finite interval from dense samples and terminal value
-- statement:
--   A right-continuous real path on a finite interval is bounded above by a given level whenever its values on a dense sequence and at the terminal point are bounded by that level.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter Topology
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.rightContinuousBoundFromDenseSamplesAndTerminalV1 (T : ℝ≥0) (d : ℕ → {t : ℝ≥0 // t ≤ T}) (hd : DenseRange d)
    (f : ℝ≥0 → ℝ) (hf : ∀ s, ContinuousWithinAt f (Ici s) s) (y : ℝ)
    (hs : ∀ n, f (d n).1 ≤ y) (hT : f T ≤ y) :
    ∀ t : ℝ≥0, t ≤ T → f t ≤ y := by sorry
