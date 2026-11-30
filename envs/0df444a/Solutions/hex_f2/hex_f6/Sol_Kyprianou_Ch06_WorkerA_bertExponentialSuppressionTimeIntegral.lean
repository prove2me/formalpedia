-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertExponentialSuppressionTimeIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:33:40.964475+00:00
-- url     : https://prove2.me/submissions/f836789e-fbfe-4d14-9d50-40feb4ca6826

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Integrating the exponential suppression in time gives the reciprocal rate. -/
theorem solution (mu : Measure Real) [SFinite mu] (B : Real → Real)
    (hB : Measurable B) (s : Set Real) (hs : MeasurableSet s)
    (hpos : ∀ x ∈ s, 0 < B x) :
    (∫⁻ t in Ioi (0 : Real), ∫⁻ x in s,
        ENNReal.ofReal (Real.exp (-B x * t)) ∂mu) =
      ∫⁻ x in s, ENNReal.ofReal (1 / B x) ∂mu := by
  rw [lintegral_lintegral_swap (f := fun t x =>
    ENNReal.ofReal (Real.exp (-B x * t))) (by
      apply Measurable.aemeasurable
      exact ((hB.comp measurable_snd).neg.mul measurable_fst).exp.ennreal_ofReal)]
  apply setLIntegral_congr_fun hs
  intro x hx
  dsimp only
  have hb : -B x < 0 := neg_neg_of_pos (hpos x hx)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi hb 0) (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le),
    integral_exp_mul_Ioi hb 0]
  simp
