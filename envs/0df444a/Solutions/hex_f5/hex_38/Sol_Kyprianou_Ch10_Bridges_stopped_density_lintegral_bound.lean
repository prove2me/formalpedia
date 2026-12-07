-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.stopped_density_lintegral_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:48:39.031178+00:00
-- url     : https://prove2.me/submissions/50cc3d26-df16-47de-9e8b-5922199e10a6

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem solution    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω}
    (D : Ω → ℝ≥0∞) (d : ℕ → Ω → ℝ≥0∞) (hd : ∀ n, Measurable (d n))
    (hlim : ∀ᵐ w ∂P.restrict A, Tendsto (fun n => d n w) atTop (nhds (D w)))
    (b : ℝ≥0∞) (hb : ∀ n, (∫⁻ w in A, d n w ∂P) ≤ b) :
    (∫⁻ w in A, D w ∂P) ≤ b := by
  have hEq : (fun w => liminf (fun n => d n w) atTop) =ᵐ[P.restrict A] D := by
    filter_upwards [hlim] with w hw
    exact hw.liminf_eq
  rw [← lintegral_congr_ae hEq]
  exact (lintegral_liminf_le hd).trans
    (liminf_le_of_frequently_le (Frequently.of_forall hb))
