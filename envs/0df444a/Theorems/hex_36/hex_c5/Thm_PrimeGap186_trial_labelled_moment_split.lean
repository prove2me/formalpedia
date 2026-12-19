-- Prove2me | Theorems.hex_36.hex_c5.Thm_PrimeGap186_trial_labelled_moment_split
-- name    : PrimeGap186.trial_labelled_moment_split
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:10:43.401157+00:00
-- url     : https://prove2.me/theorems/36c55983-d755-5bd4-b63d-2358f14e4df1
-- title:
--   Angular moments as a list of ordinary convolutions
-- statement:
--   For a distinguished exponent e and a list of remaining exponents, assign each remaining occurrence to the first coordinate or to the other d coordinates. At each retained radius the moment is d+1 times the sum over those assignments of convolutions of a one-coordinate power row with a residual moment row. Repeated exponents keep their multiplicities.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_labelled_moment_split (N d r e : ℕ) (hr : r < N) (a t : Fin N → ℝ) (s : List ℕ) :
    let M := fun n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    let splits := s.foldr (fun a (l : List (ℕ × List ℕ)) =>
      l.map (fun p => (p.1,a::p.2)) ++ l.map (fun p => (a+p.1,p.2))) [(0,[])]
    M (d+1) r (e ::ₘ (s : Multiset ℕ)) = ((d+1 : ℕ) : ℝ) *
      (splits.map (fun p => ∑ i ∈ Finset.range (r+1),
        M 1 i {e+p.1} * M d (r-i) p.2)).sum := by sorry

end PrimeGap186
