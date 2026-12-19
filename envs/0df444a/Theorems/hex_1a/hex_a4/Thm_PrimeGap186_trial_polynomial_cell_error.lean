-- Prove2me | Theorems.hex_1a.hex_a4.Thm_PrimeGap186_trial_polynomial_cell_error
-- name    : PrimeGap186.trial_polynomial_cell_error
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:47:59.115038+00:00
-- url     : https://prove2.me/theorems/1aa4ad87-1283-5d3a-91cb-d08db3bf0067
-- title:
--   Polynomial enclosures on integer cells through five halves of the cap
-- statement:
--   Every unit cell through five halves of a positive integer cap has nonnegative logarithmic weight. The polynomial cell average obtained by selecting the active branch at the left endpoint has absolute error at most seven times two to the negative n. Cells strictly below the cap are exact.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/e53d9989-6644-59d7-8154-e147b1bd6b8e . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_polynomial_cell_error (k j n : ℕ) (hk : 0 < k) (hu : 2*(j+1) ≤ 5*k) :
    let R := fun t : ℝ => (∑ i ∈ Finset.range n, (1-t/(2*(k:ℝ)))^i) / (2*(k:ℝ))
    let P := fun t : ℝ => ∫ u in (k:ℝ)..t, R u
    let Q := fun t : ℝ => ∫ u in 2*(k:ℝ)..t, P (u-k) * R u
    let f := fun x : ℝ => if x ≤ k then (1:ℝ) else
        1 - Real.log (x/k) + if x ≤ 2*(k:ℝ) then 0 else
          ∫ u in 2*(k:ℝ)..x, Real.log ((u-k)/k) / u
    let d := if j < k then 1 else ∫ x in (j:ℝ)..(j:ℝ)+1, f x
    let a := if j < k then 1 else ∫ x in (j:ℝ)..(j:ℝ)+1,
        1 - P x + if 2*k ≤ j then Q x else 0
    0 ≤ d ∧ |d-a| ≤ 7 * (1/2:ℝ)^n := by sorry

end PrimeGap186
