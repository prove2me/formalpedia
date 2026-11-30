-- Prove2me | solution 1 for LevyStochCalc.Poisson.tendsto_lintegral_enorm_pathwise
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:37:13.823541+00:00
-- url     : https://prove2.me/submissions/d89785b1-d52e-45dd-955d-6111d35bf22e

import Definitions.hex_aa.hex_0b.Def_SourceProof_d5c50c508fc9a7910c8de4bf

import Definitions.hex_29.hex_4e.Def_LevyStochCalc_Poisson_CompensatorL1_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# From energy to the mean pathwise integral

The compensator identity turns the mean of the absolute integral against the random measure into
the mean against the reference intensity, and on a window of finite intensity the latter is
controlled by the energy through the comparison of `L¹` with `L²`. So an energy-null sequence of
predictable marked integrands has pathwise compensated integrals tending to zero in mean.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

section Bound

variable {A : Set E} {T : ℝ}

end Bound

section Pathwise

variable (N : PoissonRandomMeasure P ν) {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {A : Set E} {T : ℝ}

theorem _root_.solution (hℱ : IsPoissonFiltration N ℱ) (hA : MeasurableSet A)
    (hAν : ν A ≠ ⊤) (T : ℝ) {η : ℕ → Ω → ℝ → E → ℝ}
    (hη : ∀ n, Probability.MarkedPredictable ℱ ν (η n))
    (hηm : ∀ n, Measurable fun p : Ω × ℝ × E => η n p.1 p.2.1 p.2.2)
    (hen : Tendsto (fun n => ∫⁻ ω, ∫⁻ q in Set.Ioc (0 : ℝ) T ×ˢ A,
      ‖η n ω q.1 q.2‖ₑ ^ 2 ∂(referenceIntensity ν) ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, ‖(∫ q in Set.Ioc (0 : ℝ) T ×ˢ A, η n ω q.1 q.2 ∂(N.N ω))
      - ∫ q in Set.Ioc (0 : ℝ) T ×ˢ A,
          η n ω q.1 q.2 ∂(referenceIntensity ν)‖ₑ ∂P) atTop (𝓝 0) := by
  first
  | exact Prove2MeSourceProof.h_d5c50c508fc9a7910c8de4bf
  | apply Prove2MeSourceProof.h_d5c50c508fc9a7910c8de4bf <;> assumption

