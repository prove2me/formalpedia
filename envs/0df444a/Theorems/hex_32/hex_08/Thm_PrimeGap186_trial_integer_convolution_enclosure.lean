-- Prove2me | Theorems.hex_32.hex_08.Thm_PrimeGap186_trial_integer_convolution_enclosure
-- name    : PrimeGap186.trial_integer_convolution_enclosure
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:59:39.485348+00:00
-- url     : https://prove2.me/theorems/32086747-272f-5e2d-948f-34f4dc493c9b
-- title:
--   Outward rounding for a nonnegative convolution coefficient
-- statement:
--   If integer endpoints enclose each input after scaling by a common positive integer S, summing their pairwise products with arbitrary natural multiplicities and dividing by S with directed rounding encloses the output at the same scale. This also covers zero coefficients and empty sums.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_integer_convolution_enclosure {ι : Type} [Fintype ι] (S : ℕ) (hS : 0 < S)
    (w l u p q : ι → ℕ) (x y : ι → ℝ)
    (hx : ∀ i, (l i:ℝ) ≤ S*x i ∧ S*x i ≤ u i)
    (hy : ∀ i, (p i:ℝ) ≤ S*y i ∧ S*y i ≤ q i) :
    let a := ∑ i, w i * l i * p i
    let b := ∑ i, w i * u i * q i
    let z := ∑ i, (w i:ℝ) * x i * y i
    (((a / S : ℕ) : ℝ) ≤ S*z) ∧ S*z ≤ (((b+S-1)/S : ℕ) : ℝ) := by sorry

end PrimeGap186
