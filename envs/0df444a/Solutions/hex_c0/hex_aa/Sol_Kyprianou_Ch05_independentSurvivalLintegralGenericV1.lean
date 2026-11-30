-- Prove2me | solution 1 for Kyprianou.Ch05.independentSurvivalLintegralGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:54.958056+00:00
-- url     : https://prove2.me/submissions/a9d1b7f6-8492-4895-bc25-621f93153d66

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : NNReal → Ω → E) (D : Ω → WithTop NNReal)
    (hD : Measurable D) (hW : ∀ t, AEMeasurable (W t) P)
    (hi : IndepFun D (fun w t => W t w) P)
    (f : E → ENNReal) (hf : Measurable f) (t : NNReal) :
    (∫⁻ w in {w : Ω | (t : WithTop NNReal) < D w}, f (W t w) ∂P) =
      P {w : Ω | (t : WithTop NNReal) < D w} * ∫⁻ v, f v ∂(P.map (W t)) := by
  classical
  let A : Set Ω := {w | (t : WithTop NNReal) < D w}
  have hA : MeasurableSet A := hD measurableSet_Ioi
  have hJ : Measurable ((Ioi (t : WithTop NNReal)).indicator
      (1 : WithTop NNReal → ENNReal)) := measurable_const.indicator measurableSet_Ioi
  have hI := hi.comp hJ (hf.comp (measurable_pi_apply t))
  change IndepFun (A.indicator (1 : Ω → ENNReal)) (fun w => f (W t w)) P at hI
  have hfact := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    ((measurable_const.indicator hA).aemeasurable) (hf.comp_aemeasurable (hW t)) hI
  change (∫⁻ w in A, f (W t w) ∂P) = P A * _
  rw [← lintegral_indicator hA]
  have he : A.indicator (fun w => f (W t w)) =
      fun w => A.indicator 1 w * f (W t w) := by
    simpa only [Pi.one_apply,one_mul] using funext
      (fun w => indicator_mul_left A (1 : Ω → ENNReal) (fun w => f (W t w)) (i := w))
  rw [he]
  calc
    _ = (∫⁻ w, A.indicator (1 : Ω → ENNReal) w ∂P) *
        ∫⁻ w, f (W t w) ∂P := hfact
    _ = _ := by rw [lintegral_indicator_one hA, lintegral_map' hf.aemeasurable (hW t)]
