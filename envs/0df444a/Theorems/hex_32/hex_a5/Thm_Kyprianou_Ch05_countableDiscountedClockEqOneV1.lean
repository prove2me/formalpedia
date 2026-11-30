-- Prove2me | Theorems.hex_32.hex_a5.Thm_Kyprianou_Ch05_countableDiscountedClockEqOneV1
-- name    : Kyprianou.Ch05.countableDiscountedClockEqOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:31:22.905816+00:00
-- url     : https://prove2.me/theorems/32a5ed31-7463-55db-a708-011e417a6400
-- title:
--   Countable discounted hitting supremum equals one exactly for immediate entrance
-- statement:
--   Apply the singleton discounted payoff formula and the existing discount-supremum/infimum-zero equivalence.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.countableDiscountedClockEqOneV1
    (f : ℝ≥0 → ℝ) (y : ℕ → ℝ) :
    (⨆ j : ℕ, ⨆ t : Ioi (0 : ℝ≥0),
      if f t = y j then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) = 1 ↔
    (⨅ j : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | 0 < t ∧ f t = y j})) = 0 := by sorry
