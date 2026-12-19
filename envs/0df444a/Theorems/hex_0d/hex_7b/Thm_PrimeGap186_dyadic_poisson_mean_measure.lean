-- Prove2me | Theorems.hex_0d.hex_7b.Thm_PrimeGap186_dyadic_poisson_mean_measure
-- name    : PrimeGap186.dyadic_poisson_mean_measure
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:46:19.626218+00:00
-- url     : https://prove2.me/theorems/0d7b6359-270c-5418-a55c-af091be268fd
-- title:
--   Mean measure and normalization of a weighted dyadic Poisson band
-- statement:
--   For any cap and integer band index the weighted Poisson band is a probability law. Its expected mass on each measurable set is the length of the part of that set lying in the band and below the cap.
-- source:
--   Independent dyadic band step of the prime gap 186 mission. https://prove2.me/theorems/bae42cd4-8343-568b-a38d-c3a31f908ef5 . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal
open Set

namespace PrimeGap186

theorem dyadic_poisson_mean_measure (ζ : ℝ) (i : ℤ) :
    let P := finitePoissonLaw (cappedDyadicIntensity ζ i)
    IsProbabilityMeasure P ∧ ∀ S : Set ℝ, MeasurableSet S →
      (∫⁻ a, (a : Measure ℝ) S ∂P) =
        volume (S ∩ (Ioc ((2:ℝ)^i) ((2:ℝ)^(i+1)) ∩ Ioc 0 ζ)) := by sorry

end PrimeGap186
