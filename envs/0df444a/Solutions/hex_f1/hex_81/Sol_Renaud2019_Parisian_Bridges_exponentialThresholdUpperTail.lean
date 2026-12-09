-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.exponentialThresholdUpperTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:46:12.064468+00:00
-- url     : https://prove2.me/submissions/928a08c6-6afb-4363-80e5-3beb37bf2377

import Mathlib.Probability.Distributions.Exponential

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem solution (p a : ℝ) (hp : 0 < p) (ha : 0 ≤ a) :
    expMeasure p (Ioi a) = ENNReal.ofReal (Real.exp (-p*a)) ∧
    expMeasure p (Ici a) = ENNReal.ofReal (Real.exp (-p*a)) := by
  letI : IsProbabilityMeasure (expMeasure p) := isProbabilityMeasure_expMeasure hp
  have htail : (expMeasure p).real (Ioi a) = Real.exp (-p*a) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real, cdf_expMeasure_eq hp, if_pos ha]
    simp [Measure.real, neg_mul]
  have ho : expMeasure p (Ioi a) = ENNReal.ofReal (Real.exp (-p*a)) := by
    rw [← htail, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  letI : NullSingletonClass (expMeasure p) := by
    unfold expMeasure gammaMeasure
    infer_instance
  exact ⟨ho, (measure_congr (Ioi_ae_eq_Ici (μ := expMeasure p)).symm).trans ho⟩
