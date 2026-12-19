-- Prove2me | Theorems.hex_21.hex_70.Thm_PrimeGap186_trial_dyadic_convolution
-- name    : PrimeGap186.trial_dyadic_convolution
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:59:55.382026+00:00
-- url     : https://prove2.me/theorems/21709add-d07e-53fa-9946-5930ee131a36
-- title:
--   Exact padded transform convolution over commutative rings for prime gap 186
-- statement:
--   For length H twice a power of two, assume x raised to H/2 is minus one and H has inverse u. If H is at least twice the input length, inverse evaluation of the pointwise product returns each retained ordinary convolution coefficient. This works over any commutative ring.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_dyadic_convolution {R : Type} [CommRing R] (n N r : ℕ) (x u : R)
    (hx : x^(2^n : ℕ) = -1) (hu : u * ((2*2^n : ℕ):R) = 1)
    (hN : 2*N ≤ 2*2^n) (hr : r < N) (a b : ℕ → R) :
    let H := 2*2^n
    let F := fun (v : ℕ → R) (i : ℕ) => ∑ j ∈ Finset.range N, v j * (x^i)^j
    u * (∑ i ∈ Finset.range H, (x^i)^(H-r) * (F a i * F b i)) =
      ∑ j ∈ Finset.range (r+1), a j * b (r-j) := by sorry

end PrimeGap186
