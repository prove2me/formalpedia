-- Prove2me | solution 1 for LevyStochCalc.Poisson.ae_eq_zero_of_integral_mul_compensated_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T04:14:04.899133+00:00
-- url     : https://prove2.me/submissions/1e924024-7d84-4e2c-a09b-05be6e227691

import Definitions.hex_84.hex_d6.Def_SourceProof_1c3ddaa3b8787f0fb2a5acd3

import Definitions.hex_06.hex_39.Def_LevyStochCalc_Poisson_PredictableRepresentation_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The predictable representation property of a Poisson random measure

A square-integrable weight of mean zero, measurable at the horizon for a filtration below the
augmented natural filtration of the random measure and orthogonal to every compensated integral
over the horizon, is orthogonal to the character of every finite family of window sets
(`charPairing_eq_zero`), so it vanishes by the separation of the window family
(`ae_eq_zero_of_integral_char_window`). Fed into the orthogonal decomposition
`Compensated.exists_markedHorizonIntegrand_of_mean_zero`, this represents every square-integrable
weight of mean zero measurable at the horizon as a compensated integral of a horizon integrand.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

theorem _root_.solution (N : PoissonRandomMeasure P ν)
    (hℱ : IsPoissonFiltration N ℱ) {T : ℝ} (hT : 0 < T)
    (hℱT : ℱ T ≤ Probability.aug (naturalFiltration N T) ‹MeasurableSpace Ω› P)
    {r : Ω → ℝ} (hr2 : MemLp r 2 P) (hrm : AEStronglyMeasurable[ℱ T] r P)
    (hr0 : ∫ ω, r ω ∂P = 0)
    (hperp : ∀ G : Compensated.MarkedHorizonIntegrand P ν ℱ T,
      ∫ ω, r ω * G.integral N hℱ ω ∂P = 0) :
    r =ᵐ[P] 0 := by
  exact Prove2MeSourceProof.h_1c3ddaa3b8787f0fb2a5acd3 N hℱ hT hℱT hr2 hrm hr0 hperp

