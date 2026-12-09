-- Prove2me | Theorems.hex_39.hex_69.Thm_Renaud2019_Parisian_Bridges_boundedPrimitiveOfCompactTest
-- name    : Renaud2019.Parisian.Bridges.boundedPrimitiveOfCompactTest
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:03:51.43932+00:00
-- url     : https://prove2.me/theorems/3969dfca-4772-566b-9e59-6d7ba4c3bf33
-- title:
--   Bounded primitive of compact test
-- statement:
--   The bounded primitive of compact test step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

open MeasureTheory Set intervalIntegral Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.boundedPrimitiveOfCompactTest (g : ℝ → ℝ) (hg : Continuous g) (hi : Integrable g volume)
    (M : ℝ) (hM : 0 ≤ M) (hGb : ∀ x, ‖g x‖ ≤ M) :
    let F (x : ℝ) := ∫ u in (0:ℝ)..x,g u
    (∀ x, HasDerivAt F (g x) x) ∧ Continuous F ∧ LipschitzWith M.toNNReal F ∧
    (∀ x, ‖F x‖ ≤ ∫ u, ‖g u‖) ∧
    (ContDiff ℝ 1 g → ContDiff ℝ 2 F) := by sorry
