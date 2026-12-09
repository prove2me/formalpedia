-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4BellmanStepExpectation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:11:14.278258+00:00
-- url     : https://prove2.me/submissions/3e09b3e7-81d5-454b-bcc9-aa81ce42ffc5

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

/-- For an arbitrary current action and history weight, the continuation
bound follows by integrating the pointwise envelope and using the single
conditional transition identity. -/

theorem solution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (w d : Ω → ℝ≥0∞) (Z : Ω → E)
    (H now : E → ℝ≥0∞) (future : Ω → ℝ≥0∞)
    (hd : Measurable (fun ω => w ω*d ω))
    (hK : (∫⁻ ω, future ω ∂P) = ∫⁻ ω, w ω*H (Z ω) ∂P)
    (hEnv : ∀ ω, d ω+H (Z ω) ≤ now (Z ω)) :
    (∫⁻ ω, w ω*d ω+future ω ∂P) ≤ ∫⁻ ω, w ω*now (Z ω) ∂P := by
  calc (∫⁻ ω, w ω*d ω+future ω ∂P) = (∫⁻ ω, w ω*d ω ∂P) + ∫⁻ ω, future ω ∂P := lintegral_add_left hd _
    _ = (∫⁻ ω, w ω*d ω ∂P) + ∫⁻ ω, w ω*H (Z ω) ∂P := by rw [hK]
    _ ≤ ∫⁻ ω, w ω*d ω + w ω*H (Z ω) ∂P := le_of_eq (lintegral_add_left hd _).symm
    _ ≤ ∫⁻ ω, w ω*now (Z ω) ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [← mul_add]
      gcongr; exact hEnv ω
#print axioms solution
