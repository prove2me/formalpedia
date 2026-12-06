-- Prove2me | Theorems.hex_2c.hex_4a.Thm_Kyprianou_Ch09_McKean_sourceActualInfimumMoment
-- name    : Kyprianou.Ch09.McKean.sourceActualInfimumMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:24:53.450164+00:00
-- url     : https://prove2.me/theorems/2c4a3f6f-58a3-5ac4-b0ab-8e554898e24b
-- title:
--   Observed infimum moment under the product clock law
-- statement:
--   Transport the actual infimum observer to the pushed-forward clock law and identify its bounded exponential moment.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

/-- The measurable genuine-horizon path observable computes the original
killed-infimum moment, without replacing the given clock on any unnoticed
positive-measure set. -/

theorem Kyprianou.Ch09.McKean.sourceActualInfimumMoment {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q : ℝ) (hX : SourceModel P X F) (he : AEMeasurable e ν)
    (hDomain : McKeanDomain P ν X q e)
    (J : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hJM : Measurable J)
    (hJS : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t}) →
      ∀ R : WithTop ℝ≥0, BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R}) →
      J (f,R) = sInf (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ R})) :
    let M := ν.map e
    let Z := fun p : Ω × WithTop ℝ≥0 => J ((fun t => X t p.1),p.2)
    let H := fun p : Ω × E => (p.1,e p.2)
    (P.prod ν).map H = P.prod M ∧ Measurable Z ∧
      (∀ᵐ p ∂P.prod M, Z p = pathInfAt X p.2 p.1 ∧ Z p ≤ 0) ∧
      (∀ᵐ p ∂P.prod ν, Z (H p) = pathInfAt X (e p.2) p.1) ∧
      (∫ p, Real.exp (Z p) ∂P.prod M) = killedInfimumMoment P ν X e := by sorry
