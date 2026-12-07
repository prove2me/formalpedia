-- Prove2me | Theorems.hex_2b.hex_88.Thm_Kyprianou_Ch10_Bridges_rational_path_passage_measurable
-- name    : Kyprianou.Ch10.Bridges.rational_path_passage_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:21:46.170145+00:00
-- url     : https://prove2.me/theorems/2b88bd6b-5f20-5c54-a91b-2b4acf60ee6b
-- title:
--   Rational tests make strict upward path passage measurable
-- statement:
--   A countable rational infimum is measurable for the cylinder sigma algebra. Right continuity and a start not above the threshold identify it with actual strict first passage.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.rational_path_passage_measurable :
    let R := fun (z : ℝ) (f : Time → ℝ) =>
      sInf ((fun q : ℚ => (Real.toNNReal (q : ℝ) : Mass)) ''
        {q : ℚ | z < f (Real.toNNReal (q : ℝ))})
    Measurable (fun p : ℝ × (Time → ℝ) => R p.1 p.2) ∧
    ∀ (z : ℝ) (f : Time → ℝ),
      f 0 ≤ z → (∀ t : Time, ContinuousWithinAt f (Ici t) t) →
      R z f = (show Mass from Kyprianou.Ch03.firstHittingTime (fun t (_ : Unit) => f t) (Ioi z) ()) := by sorry
