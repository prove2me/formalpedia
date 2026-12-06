-- Prove2me | Theorems.hex_39.hex_8f.Thm_Kyprianou_Ch09_McKean_exponentialResidualMeasure
-- name    : Kyprianou.Ch09.McKean.exponentialResidualMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:31:32.63899+00:00
-- url     : https://prove2.me/theorems/398f1ccf-7023-5b39-a98a-557863be8eed
-- title:
--   Shifted survival law for finite-rate and infinite exponential clocks
-- statement:
--   Let M be a probability law on nonnegative extended times with survival probability exp(-q s) at every finite s. For finite t, restrict M to times strictly after t and subtract t. This is exp(-q t) times the original law M, including at q=0.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The finite-time shifted survival law of a possibly infinite independent
exponential clock. The same equality covers the discount-zero clock. -/

theorem Kyprianou.Ch09.McKean.exponentialResidualMeasure (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M] (q : ℝ)
    (hM : ∀ s : ℝ≥0, M (Set.Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ)))) (t : ℝ≥0) :
    Measure.map (fun u : WithTop ℝ≥0 => u - (t : WithTop ℝ≥0))
      (M.restrict (Set.Ioi (t : WithTop ℝ≥0))) =
    ENNReal.ofReal (Real.exp (-q * (t : ℝ))) • M := by sorry
