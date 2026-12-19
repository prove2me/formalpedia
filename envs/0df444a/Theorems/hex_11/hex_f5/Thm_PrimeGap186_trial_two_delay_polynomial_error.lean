-- Prove2me | Theorems.hex_11.hex_f5.Thm_PrimeGap186_trial_two_delay_polynomial_error
-- name    : PrimeGap186.trial_two_delay_polynomial_error
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:46:51.860923+00:00
-- url     : https://prove2.me/theorems/11f5d5c0-190b-587c-b384-c1a227f95cfd
-- title:
--   Uniform polynomial error for the two-delay logarithmic density
-- statement:
--   On the interval from k to 3k, replace each reciprocal by its centered geometric polynomial and each logarithm by the corresponding primitive. The resulting two polynomial pieces approximate the density with uniform error at most seven times two to the negative n.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/e53d9989-6644-59d7-8154-e147b1bd6b8e . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_two_delay_polynomial_error (k x : ℝ) (hk : 0 < k) (hx : k ≤ x) (hu : x ≤ 3*k) (n : ℕ) :
    let R := fun t : ℝ => (∑ i ∈ Finset.range n, (1-t/(2*k))^i) / (2*k)
    let P := fun t : ℝ => ∫ u in k..t, R u
    let Q := fun t : ℝ => ∫ u in 2*k..t, P (u-k) * R u
    let f := 1 - Real.log (x/k) + if x ≤ 2*k then 0 else
        ∫ u in 2*k..x, Real.log ((u-k)/k) / u
    |f - (1 - P x + if x ≤ 2*k then 0 else Q x)| ≤ 7 * (1/2:ℝ)^n := by sorry

end PrimeGap186
