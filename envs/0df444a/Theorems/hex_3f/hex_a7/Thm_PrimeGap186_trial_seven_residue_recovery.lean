-- Prove2me | Theorems.hex_3f.hex_a7.Thm_PrimeGap186_trial_seven_residue_recovery
-- name    : PrimeGap186.trial_seven_residue_recovery
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:58:21.17978+00:00
-- url     : https://prove2.me/theorems/3fa792cd-50c1-594c-9523-2d9d2e0c89d5
-- title:
--   Exact recovery of weighted convolution coefficients from seven residues
-- statement:
--   For the seven actual moduli of the prime gap 186 computation, matching residues determine a nonnegative weighted convolution coefficient whenever the candidate is bounded by the mass estimate and that estimate is below the product.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_seven_residue_recovery (N m r v : ℕ) (hr : r < N) (w : Fin m → ℕ)
    (a b : Fin m → ℕ → ℕ) :
    let mass := ∑ e, w e * (∑ i ∈ Finset.range N, a e i) * (∑ j ∈ Finset.range N, b e j)
    let c := ∑ e, w e * ∑ i ∈ Finset.range (r+1), a e i * b e (r-i)
    mass < 346583711754581522845140336323120752528993943572468133492350786438770526909088959327269567664269164938560353992610828952255332353 → v ≤ mass →
    (∀ p ∈ ([2305843009211596801,2305843009210023937,2305843009208713217,2305843009202159617,2305843009200586753,2305843009196916737,2305843009195868161] : List ℕ), (v : ZMod p) = (c : ZMod p)) →
    v = c := by sorry

end PrimeGap186
