-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.integral_mul_integral_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:05:05.612993+00:00
-- url     : https://prove2.me/submissions/fffa25fc-2009-46f6-9deb-8f0dff39d2df

import Definitions.hex_e3.hex_b3.Def_SourceProof_cc04f7a83f7e31f30eccd6e0

import Definitions.hex_9a.hex_99.Def_LevyStochCalc_Poisson_CompensatedPullOut_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The perp bridge for the compensated integral

A weight measurable before a horizon does not see the compensated integral beyond it: the
increment is a martingale increment, and conditioning on the horizon kills it. So orthogonality
to every admissible integrand over `[0, T]` extends to every admissible integrand over any
larger horizon. This is the marked counterpart of the Brownian perp bridge.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section Congr

end Congr

section Clip

namespace MarkedHorizonIntegrand

end MarkedHorizonIntegrand

end Clip

section Bridge

theorem _root_.solution (N : PoissonRandomMeasure P ν)
    (hℱ : IsPoissonFiltration N ℱ) {T : ℝ} (hT : 0 < T) {z : Ω → ℝ} (hz2 : MemLp z 2 P)
    (hzm : AEStronglyMeasurable[ℱ T] z P)
    (hperp : ∀ G : MarkedHorizonIntegrand P ν ℱ T, ∫ ω, z ω * G.integral N hℱ ω ∂P = 0)
    {R : ℝ} (hTR : T ≤ R) (G : MarkedHorizonIntegrand P ν ℱ R) :
    ∫ ω, z ω * G.integral N hℱ ω ∂P = 0 := by
  first
  | exact Prove2MeSourceProof.h_cc04f7a83f7e31f30eccd6e0
  | apply Prove2MeSourceProof.h_cc04f7a83f7e31f30eccd6e0 <;> assumption

