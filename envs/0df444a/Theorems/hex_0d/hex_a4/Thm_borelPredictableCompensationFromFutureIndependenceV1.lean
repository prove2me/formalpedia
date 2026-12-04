-- Prove2me | Theorems.hex_0d.hex_a4.Thm_borelPredictableCompensationFromFutureIndependenceV1
-- name    : borelPredictableCompensationFromFutureIndependenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:09:59.329921+00:00
-- url     : https://prove2.me/theorems/0da4c95e-1097-57c7-91a9-6c9cfbd4321d
-- title:
--   Borel predictable compensation from future-independent Poisson marks
-- statement:
--   For a Poisson random measure whose future rectangle counts are independent of the filtration's observed past, every nonnegative Borel predictable marked kernel satisfies the exact compensation identity, without smoothness or a finite count moment assumption.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_78.hex_2f.Thm_Kyprianou_Ch04_actualPoissonFutureIndependenceV1
import Theorems.hex_11.hex_6e.Thm_Kyprianou_Ch04_predictableCompensationFromRectangleCounts
import Mathlib.Probability.Independence.Integration
import Theorems.hex_6c.hex_9d.Thm_ProbabilityTheory_integral_id_poissonMeasure
import Theorems.hex_b5.hex_16.Thm_ProbabilityTheory_integrable_id_poissonMeasure
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

open LevyStochCalc.Poisson Kyprianou.Ch04
open scoped NNReal

theorem borelPredictableCompensationFromFutureIndependenceV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hInd : IsFutureIndependentPoissonMeasure P ν F N)
    (psi : ℝ → ℝ → Ω → ENNReal)
    (hPsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Ω) × ℝ => psi (z.1.1 : ℝ) z.2 z.1.2)) :
    ∀ t : NNReal,
      (∫⁻ w, ∫⁻ z in Icc (0 : ℝ) (t : ℝ) ×ˢ univ, psi z.1 z.2 w ∂(N.N w) ∂P) =
      (∫⁻ w, ∫⁻ s in Icc (0 : ℝ) (t : ℝ), (∫⁻ mark, psi s mark w ∂ν) ∂volume ∂P) := by sorry
