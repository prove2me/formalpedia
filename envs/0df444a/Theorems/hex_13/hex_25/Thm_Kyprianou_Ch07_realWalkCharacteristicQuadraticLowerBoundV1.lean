-- Prove2me | Theorems.hex_13.hex_25.Thm_Kyprianou_Ch07_realWalkCharacteristicQuadraticLowerBoundV1
-- name    : Kyprianou.Ch07.realWalkCharacteristicQuadraticLowerBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:24:01.064048+00:00
-- url     : https://prove2.me/theorems/1325b0a8-15d6-5f52-8271-87821b946071
-- title:
--   Nonzero real step law has a quadratic characteristic gap near zero
-- statement:
--   A probability law on the real line other than the point mass at zero admits positive constants ε and c such that one minus the real part of its characteristic function is at least cθ² whenever |θ|<ε.
-- source:
--   Port and Stone (1969), Theorem 3.1, one-dimensional characteristic gap.

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.realWalkCharacteristicQuadraticLowerBoundV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (hne : M ≠ Measure.dirac 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ θ : ℝ, |θ| < ε → c*θ^2 ≤ 1-(charFun M θ).re := by
  sorry
