-- Prove2me | solution 1 for ElliottHalberstam.largeSieve
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:37:57.431258+00:00
-- url     : https://prove2.me/submissions/ab8818db-836f-4e29-b9c9-c5315ed49d88

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Theorems.hex_a4.hex_29.Thm_ElliottHalberstam_dual_largeSieve
import Theorems.hex_27.hex_6d.Thm_ElliottHalberstam_duality
import Mathlib

/-!
# The large sieve inequality

Let `α_r` be real numbers that are `δ`-separated modulo `1`: `‖α_r − α_s‖ ≥ δ` for `r ≠ s`, where
`‖x‖` is the distance from `x` to the nearest integer (`distInt`). Then for all complex `a_n`,

`∑_r |∑_{n < N} a_n e((M + n) α_r)|² ≤ (4 N + 5/δ + 4) ∑_{n < N} |a_n|²`,  `e(x) = exp(2πix)`

(`largeSieve`). The constant is not the optimal `N + 1/δ − 1`, but it is of the right order
`N + 1/δ`, which is all that the Bombieri–Vinogradov theorem needs.

The proof is elementary (finite sums only):

* by duality (`duality`) it is enough to bound `∑_n |∑_r b_r e(n α_r)|²`;
* that sum over a window of `H` consecutive `n` is at most `1/H` times the sum of
  `|F(c + k + l)|²` over `k, l < 2H` (`window_le`), and the latter equals
  `∑_{r,s} b_r \bar b_s e(c(α_r − α_s)) D(α_r − α_s)²` with the Dirichlet kernel
  `D(β) = ∑_{k < 2H} e(kβ)` (`sum_sum_normSq_eq`);
* `|D(β)| ≤ 1/(2‖β‖)` (`norm_dirichlet_mul_le`), and `∑_{s ≠ r} 1/(4‖α_s − α_r‖²) ≤ 1/δ²`
  because each shell `jδ ≤ ‖α_s − α_r‖ < (j+1)δ` contains at most two points
  (`sum_spaced_le`).
-/

open Finset

namespace ElliottHalberstam

/-! ### The exponential `e(x)` and the distance to the nearest integer -/































/-! ### Well-spaced points -/





/-! ### Duality -/



/-! ### The dual inequality -/



variable {ι : Type*}





variable [DecidableEq ι]







end ElliottHalberstam



open Finset
open ElliottHalberstam
variable {ι : Type*}
variable [DecidableEq ι]

/-- **The large sieve inequality.** If the `α_r` are `δ`-separated modulo `1`, then
`∑_r |∑_{n < N} a_n e((M + n) α_r)|² ≤ (4N + 5/δ + 4) ∑_{n < N} |a_n|²`. -/
theorem solution (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (M : ℝ) (N : ℕ)
    (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ range N, a n * eC ((M + n) * α r)‖ ^ 2 ≤
      (4 * N + 5 / δ + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 :=
  duality s (range N) (fun r n ↦ eC ((M + n) * α r)) (by positivity)
    (fun b ↦ dual_largeSieve α s hδ hsep b M N) a
