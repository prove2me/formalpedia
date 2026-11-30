-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_congr_filtration
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:00:39.840517+00:00
-- url     : https://prove2.me/submissions/d0eee46d-8de8-499b-ac77-5556523dc30e

import Definitions.hex_75.hex_e6.Def_SourceProof_bf1e37b50d3528bd4d7f3e39

import Definitions.hex_25.hex_7f.Def_LevyStochCalc_Brownian_ItoAlgebraAssociativity_F000
import Definitions.hex_c2.hex_81.Def_LevyStochCalc_Brownian_ItoAlgebraAssociativity_F002
import Definitions.hex_8f.hex_4c.Def_LevyStochCalc_Brownian_ItoDriverLinear_F000
import Definitions.hex_06.hex_39.Def_LevyStochCalc_Poisson_PredictableRepresentation_F000
import Definitions.hex_14.hex_97.Def_LevyStochCalc_Poisson_PredictableRepresentation_F001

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

theorem _root_.solution     (W : LevyStochCalc.Brownian.BrownianMotion P)
    (ℱ 𝒢 : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱ : IsBrownianFiltration W ℱ) (h𝒢 : IsBrownianFiltration W 𝒢)
    (hle : ∀ t, ℱ t ≤ 𝒢 t) (H : Ω → ℝ → ℝ) (hm : Measurable (Function.uncurry H))
    (hp : Probability.ProgressivelyMeasurable ℱ H)
    (hp' : Probability.ProgressivelyMeasurable 𝒢 H)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (T : ℝ) :
    stochasticIntegralBrownian W ℱ hℱ H hm hp hq T
      =ᵐ[P] stochasticIntegralBrownian W 𝒢 h𝒢 H hm hp' hq T := by
  first
  | exact Prove2MeSourceProof.h_bf1e37b50d3528bd4d7f3e39
  | apply Prove2MeSourceProof.h_bf1e37b50d3528bd4d7f3e39 <;> assumption

