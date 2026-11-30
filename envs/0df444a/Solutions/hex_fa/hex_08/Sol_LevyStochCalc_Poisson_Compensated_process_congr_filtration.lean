-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.process_congr_filtration
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:00:20.048574+00:00
-- url     : https://prove2.me/submissions/494fef25-e474-4a15-80cc-0ca0070ea7b7

import Definitions.hex_8c.hex_73.Def_SourceProof_d2f9dc9e3005aab0038c8983

import Definitions.hex_72.hex_77.Def_LevyStochCalc_Brownian_ItoFiltrationChange_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The stochastic integrals under a change of filtration

The `L²` Brownian Itô integral and the `L²` Itô–Lévy integral against a compensated Poisson
random measure are each assembled from an approximating sequence of elementary integrands
selected relative to a filtration, so one integrand integrated against one driver over two
filtrations gives two constructions. The elementary integral of such an approximant mentions no
filtration, and the `L²` distance between two elementary integrals, or between an elementary
integral and the limit, is the energy of the difference of the integrands; both constructions
are therefore the `L²`-limit of a single sequence, and they agree almost everywhere. Passing to
the augmented filtration is the case of interest, since that filtration satisfies the usual
conditions.

## Main statements

* `LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_congr_filtration` — the Brownian
  integral over `ℱ` agrees almost everywhere with the integral over a larger filtration.
* `LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_augFiltration` — the Brownian integral
  over `ℱ` agrees almost everywhere with the integral over `augFiltration ℱ P`.
* `LevyStochCalc.Poisson.Compensated.process_congr_filtration`,
  `LevyStochCalc.Poisson.Compensated.stochasticIntegral_congr_filtration`,
  `LevyStochCalc.Poisson.Compensated.stochasticIntegral_augFiltration` — the same three
  statements for the compensated Poisson integral.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

end LevyStochCalc.Brownian.Ito

namespace LevyStochCalc.Poisson.Compensated

open MeasureTheory
open scoped NNReal ENNReal

universe v
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]

theorem _root_.solution     (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (ℱ 𝒢 : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱ : IsPoissonFiltration N ℱ) (h𝒢 : IsPoissonFiltration N 𝒢)
    (hle : ∀ t, ℱ t ≤ 𝒢 t) (φ : Ω → ℝ → E → ℝ)
    (hm : Measurable (fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2))
    (hp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hp' : Probability.MarkedProgressivelyMeasurable 𝒢 φ)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (T : ℝ) :
    process N ℱ hℱ φ hm hp hq T =ᵐ[P] process N 𝒢 h𝒢 φ hm hp' hq T := by
  first
  | exact Prove2MeSourceProof.h_d2f9dc9e3005aab0038c8983
  | apply Prove2MeSourceProof.h_d2f9dc9e3005aab0038c8983 <;> assumption

