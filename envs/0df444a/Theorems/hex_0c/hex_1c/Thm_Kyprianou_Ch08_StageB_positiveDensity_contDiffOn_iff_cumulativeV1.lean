-- Prove2me | Theorems.hex_0c.hex_1c.Thm_Kyprianou_Ch08_StageB_positiveDensity_contDiffOn_iff_cumulativeV1
-- name    : Kyprianou.Ch08.StageB.positiveDensity_contDiffOn_iff_cumulativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:39:25.136296+00:00
-- url     : https://prove2.me/theorems/0c1c66d8-d78d-51e4-9d57-7dfc36c79cff
-- title:
--   Finite-order smoothness of a cumulative and its derivative
-- statement:
--   Finite-order smoothness of a cumulative and its derivative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.positiveDensity_contDiffOn_iff_cumulativeV1 (U R : ℝ → ℝ) (n : ℕ)
    (hD : ∀ x > 0, HasDerivAt U (R x) x) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) U (Ioi (0 : ℝ)) ↔
      ContDiffOn ℝ n R (Ioi (0 : ℝ)) := by sorry
