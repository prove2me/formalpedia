-- Prove2me | Theorems.hex_1b.hex_05.Thm_Kyprianou_Ch06_WorkerC_genuineBivariatePathLawOfModification
-- name    : Kyprianou.Ch06.WorkerC.genuineBivariatePathLawOfModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:07:28.091141+00:00
-- url     : https://prove2.me/theorems/1b0596d6-68a3-57a1-99e0-a22292412a2e
-- title:
--   A measurable cadlag modification defines a probability law on the genuine bivariate path subtype
-- statement:
--   If a raw coordinate law has a measurable modification with almost surely zero-starting monotone cadlag bivariate paths, there exists a probability measure on the subtype of exactly those paths with its trace sigma algebra whose pushforward to raw coordinate space equals the given coordinate law.
-- source:
--   Kyprianou (2006), Theorem 6.10, genuine regular path-space witness.

import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.genuineBivariatePathLawOfModification (Q : Measure (NNReal → NNReal × NNReal))
    [IsProbabilityMeasure Q]
    (Y : NNReal → (NNReal → NNReal × NNReal) → NNReal × NNReal)
    (hY : ∀ t, Measurable (Y t))
    (hmod : ∀ t, Y t =ᵐ[Q] (fun z => z t))
    (hGood : ∀ᵐ z ∂Q, Y 0 z = (0,0) ∧
      Monotone (fun t : NNReal => (Y t z).1) ∧
      Monotone (fun t : NNReal => (Y t z).2) ∧
      ∀ t : NNReal, ContinuousWithinAt (fun u => Y u z) (Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto (fun u => Y u z) (nhdsWithin t (Iio t)) (nhds x))) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧
      Monotone (fun t : NNReal => (p t).1) ∧
      Monotone (fun t : NNReal => (p t).2) ∧
      ∀ t : NNReal, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
    ∃ R : Measure Path, IsProbabilityMeasure R ∧ Measure.map Subtype.val R = Q := by
  sorry
