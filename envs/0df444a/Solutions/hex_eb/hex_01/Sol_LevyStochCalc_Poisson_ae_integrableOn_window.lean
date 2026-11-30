-- Prove2me | solution 1 for LevyStochCalc.Poisson.ae_integrableOn_window
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:37:09.570129+00:00
-- url     : https://prove2.me/submissions/b4bc73d2-147b-4e28-ba4e-7a976372f6a5

import Definitions.hex_8c.hex_f7.Def_SourceProof_6572ebe1e254a873e7002b18

import Definitions.hex_36.hex_d3.Def_LevyStochCalc_Poisson_Compensator_F000
import Definitions.hex_09.hex_6d.Def_LevyStochCalc_Poisson_Compensator_F001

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
    (hAν : ν A ≠ ⊤) (T : ℝ) {η : Ω → ℝ → E → ℝ}
    (hη : Probability.MarkedPredictable ℱ ν η)
    (hm : Measurable fun p : Ω × ℝ × E => η p.1 p.2.1 p.2.2)
    (hen : ∫⁻ ω, ∫⁻ q in Set.Ioc (0 : ℝ) T ×ˢ A,
      ‖η ω q.1 q.2‖ₑ ^ 2 ∂(referenceIntensity ν) ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, IntegrableOn (fun q : ℝ × E => η ω q.1 q.2) (Set.Ioc (0 : ℝ) T ×ˢ A) (N.N ω)
      ∧ IntegrableOn (fun q : ℝ × E => η ω q.1 q.2) (Set.Ioc (0 : ℝ) T ×ˢ A)
          (referenceIntensity ν) := by
  first
  | exact Prove2MeSourceProof.h_6572ebe1e254a873e7002b18
  | apply Prove2MeSourceProof.h_6572ebe1e254a873e7002b18 <;> assumption

