-- Prove2me | Theorems.hex_1d.hex_19.Thm_SubsetSumPartialMatch_SubsetSum_tape_attempts_exp_bound
-- name    : SubsetSumPartialMatch.SubsetSum.tape_attempts_exp_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:58:20.31568+00:00
-- url     : https://prove2.me/theorems/1d19fab5-4490-48ae-81da-37d3594b6fad
-- title:
--   $(1-1/(2n))^{n^2}\le e^{-n/2}$
-- statement:
--   For every integer $n\ge1$,
--   $$\Bigl(1-\frac1{2n}\Bigr)^{n^2}\le e^{-n/2}.$$
--
--   In the proof of Theorem 2.2, each of the $n^2$ attempts in the good layer succeeds with probability at least $1/(2n)$, so this bounds the probability that all of them fail.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, p. 14 (Putting things together: h drawn uniformly from H_p as on p. 11; n² independent attempts per layer, failure probability (1-1/(2n))^{n²}, exponentially small).

import Mathlib

namespace SubsetSumPartialMatch.SubsetSum

/-- The final estimate of the proof of Theorem 2.2 (p. 14): `n²` attempts, each succeeding with
probability at least `1/(2n)`, all fail with probability at most
`(1 - 1/(2n))^{n²} ≤ e^{-n/2}`. -/
theorem tape_attempts_exp_bound (n : ℕ) (hn : 1 ≤ n) :
    (1 - 1 / (2 * (n : ℝ))) ^ (n ^ 2) ≤ Real.exp (-(n : ℝ) / 2) := by sorry

end SubsetSumPartialMatch.SubsetSum
