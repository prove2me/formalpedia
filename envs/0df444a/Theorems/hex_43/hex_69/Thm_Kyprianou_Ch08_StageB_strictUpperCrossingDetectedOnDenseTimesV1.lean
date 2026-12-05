-- Prove2me | Theorems.hex_43.hex_69.Thm_Kyprianou_Ch08_StageB_strictUpperCrossingDetectedOnDenseTimesV1
-- name    : Kyprianou.Ch08.StageB.strictUpperCrossingDetectedOnDenseTimesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:45:48.510623+00:00
-- url     : https://prove2.me/theorems/43699975-82b9-50e9-8888-e5b8d0580d56
-- title:
--   Detecting strict upper crossings on dense times
-- statement:
--   For a right-continuous path, any strict upper crossing by a given time is either a crossing at that endpoint or a crossing at an earlier time in any dense set. Finiteness of the unbounded strict-passage clock is equivalent to a crossing at one positive time of that dense set.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.strictUpperCrossingDetectedOnDenseTimesV1 (f : ℝ≥0 → ℝ) (hf : ∀ u, ContinuousWithinAt f (Ici u) u)
    (S : Set ℝ≥0) (hS : Dense S) (a : ℝ) :
    (∀ t : ℝ≥0,
      (∃ u : ℝ≥0, 0 < u ∧ u ≤ t ∧ a < f u) ↔
        (0 < t ∧ a < f t) ∨ (∃ u : S, 0 < u.1 ∧ u.1 < t ∧ a < f u.1)) ∧
    (tauPlus (fun u (_ : Unit) => f u) a () ≠ ⊤ ↔
      ∃ u : {u : S // 0 < u.1}, a < f u.1.1) := by sorry
