-- Prove2me | Theorems.hex_2c.hex_86.Thm_Kyprianou_Ch08_StageB_positiveScaleMeasureDensityOfContDiffOneV1
-- name    : Kyprianou.Ch08.StageB.positiveScaleMeasureDensityOfContDiffOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:55:28.879755+00:00
-- url     : https://prove2.me/theorems/2c8610e8-9a51-5aab-a987-1e72a830cae0
-- title:
--   The derivative density of a finite continuously differentiable scale measure
-- statement:
--   For a finite scale measure whose cumulative scale is continuously differentiable at positive levels, its restriction to the positive half-line has Lebesgue density the scale derivative. This nonnegative derivative, extended by zero, is integrable on the real line.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.positiveScaleMeasureDensityOfContDiffOneV1 (W : ℝ → ℝ) (m : Measure ℝ) [IsFiniteMeasure m]
    (hW₀ : ContinuousOn W (Ici (0 : ℝ)))
    (hmono : MonotoneOn W (Ici (0 : ℝ)))
    (hW₁ : ContDiffOn ℝ 1 W (Ioi (0 : ℝ)))
    (hM : ∀ a b : ℝ, 0 ≤ a → a ≤ b → m (Ioc a b) = ENNReal.ofReal (W b - W a)) :
    let f := (Ioi (0 : ℝ)).indicator (deriv W)
    (∀ x : ℝ, 0 ≤ f x) ∧ Integrable f volume ∧
    m.restrict (Ioi 0) = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by sorry
