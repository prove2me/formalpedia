-- Prove2me | Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
-- name    : Kyprianou.Ch08.StageB.reflectedInfStrictClockCountablePairsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:32:46.309998+00:00
-- url     : https://prove2.me/theorems/31c49df1-efbd-5ae9-b5b0-883866cea139
-- title:
--   Countable measurable clock for strict infimum-reflected passage
-- statement:
--   For any initial storage and positive strict barrier, the infimum-reflected exit clock of a locally bounded-below right-continuous path is a measurable functional of values on any countable dense time set. The test uses the current coordinate plus the initial storage or a strictly earlier coordinate with the required gap.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped Classical NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.reflectedInfStrictClockCountablePairsV1 (S : Set ℝ≥0) [Countable S] (hS : Dense S) (x a : ℝ) (ha : 0 < a) :
    let R : (S → ℝ) → WithTop ℝ≥0 := fun z =>
      ⨅ v : S, if 0 < v.1 ∧ (a < z v + x ∨ ∃ u : S, u.1 < v.1 ∧ a < z v - z u) then
        (v.1 : WithTop ℝ≥0) else ⊤
    Measurable R ∧
      ∀ (f : ℝ≥0 → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) →
        reflectedInfExit (fun t (_ : Unit) => f t) x a () = R (fun s => f s.1) := by sorry
