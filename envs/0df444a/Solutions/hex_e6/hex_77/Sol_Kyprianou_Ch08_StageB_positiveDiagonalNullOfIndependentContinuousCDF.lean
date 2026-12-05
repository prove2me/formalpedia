-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveDiagonalNullOfIndependentContinuousCDF
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:51:09.345393+00:00
-- url     : https://prove2.me/submissions/b77a0772-b70a-491e-8648-88ffcdd47598

import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Prod

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- Independent reserve and infimum depth cannot agree at a positive
    reserve when the depth CDF is continuous on the positive half-line. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → ℝ × ℝ) (hD : Measurable D)
    (ν ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hLaw : P.map D = ν.prod ρ)
    (hC : ContinuousOn (cdf ρ) (Ioi (0 : ℝ))) :
    P {w | 0 < (D w).1 ∧ (D w).1 = (D w).2} = 0 := by
  let A : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 = p.2}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_eq_fun measurable_fst measurable_snd)
  have hrho (x : ℝ) (hx : 0 < x) : ρ {x} = 0 := by
    have hc : ContinuousAt (cdf ρ) x :=
      (hC x (show x ∈ Ioi (0 : ℝ) from hx)).continuousAt (Ioi_mem_nhds hx)
    rw [← measure_cdf ρ, StieltjesFunction.measure_singleton,
      hc.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]
  have hprod : (ν.prod ρ) A = 0 := by
    apply (Measure.measure_prod_null hA).2
    exact Eventually.of_forall fun x => by
      change ρ (Prod.mk x ⁻¹' A) = 0
      by_cases hx : 0 < x
      · have hset : Prod.mk x ⁻¹' A = {x} := by
          ext y
          simp [A, hx, eq_comm]
        rw [hset, hrho x hx]
      · have hset : Prod.mk x ⁻¹' A = ∅ := by
          ext y
          simp [A, hx]
        rw [hset, measure_empty]
  change P (D ⁻¹' A) = 0
  rw [← Measure.map_apply hD hA, hLaw, hprod]
