-- Prove2me | Theorems.hex_26.hex_41.Thm_Kyprianou_Ch06_WorkerA_bertCompoundPoissonIIDMixture
-- name    : Kyprianou.Ch06.WorkerA.bertCompoundPoissonIIDMixture
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:37:02.404694+00:00
-- url     : https://prove2.me/theorems/2641a501-6ad2-521c-a96c-178c6312e3a4
-- title:
--   Compound Poisson law as the Poisson-weighted iid mark sum mixture
-- statement:
--   The compound Poisson law with finite intensity r times a probability mark law is exactly the Poisson(r) mixture of finite iid mark sums, including the zero-count case.
-- source:
--   Maller (2018), finite compound Poisson approximation, conditioning on the count.

import Theorems.hex_70.hex_a1.Thm_Kyprianou_Ch03_momentCPCharPowV1
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertCompoundPoissonIIDMixture (F : Measure Real) [IsProbabilityMeasure F] (r : NNReal) :
    KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F) =
      Measure.sum (fun n : Nat => poissonMeasure r {n} •
        (Measure.pi (fun _ : Fin n => F)).map (fun z => ∑ i, z i)) := by
  sorry
