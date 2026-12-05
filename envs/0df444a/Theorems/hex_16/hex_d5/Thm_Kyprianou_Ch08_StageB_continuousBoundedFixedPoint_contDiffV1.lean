-- Prove2me | Theorems.hex_16.hex_d5.Thm_Kyprianou_Ch08_StageB_continuousBoundedFixedPoint_contDiffV1
-- name    : Kyprianou.Ch08.StageB.continuousBoundedFixedPoint_contDiffV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:33:24.454876+00:00
-- url     : https://prove2.me/theorems/16d54149-5c9c-58dc-b09f-3dca95b1a15e
-- title:
--   Smoothness of bounded fixed points under a derivative contraction
-- statement:
--   If the operator contracts the supremum norm and all derivatives up to a finite order, its bounded fixed point with smooth bounded forcing has the same order of regularity.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.continuousBoundedFixedPoint_contDiffV1 (T : (ℝ → ℝ) → (ℝ → ℝ)) (v g : ℝ → ℝ) (n : ℕ) (ρ M : ℝ) (C : ℕ → ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hTsub : ∀ f h : ℝ → ℝ, Continuous f → Continuous h →
      (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) → (∃ B : ℝ, ∀ x, ‖h x‖ ≤ B) →
      T (f-h) = T f - T h)
    (hTcont : ∀ (f : ℝ → ℝ) (B : ℝ), Continuous f → (∀ x, ‖f x‖ ≤ B) →
      Continuous (T f) ∧ ∀ x, ‖T f x‖ ≤ ρ * B)
    (hTdiff : ∀ (f : ℝ → ℝ) (B : ℕ → ℝ), ContDiff ℝ n f →
      (∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ B j) →
      ContDiff ℝ n (T f) ∧ ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (T f) x‖ ≤ ρ * B j)
    (hvc : Continuous v) (hvb : ∀ x, ‖v x‖ ≤ M)
    (hg : ContDiff ℝ n g) (hgb : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j g x‖ ≤ C j)
    (hfix : v = g + T v) : ContDiff ℝ n v := by sorry
