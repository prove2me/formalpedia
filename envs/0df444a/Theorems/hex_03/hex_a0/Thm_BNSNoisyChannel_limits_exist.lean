-- Prove2me | Theorems.hex_03.hex_a0.Thm_BNSNoisyChannel_limits_exist
-- name    : BNSNoisyChannel.limits_exist
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:42.490476+00:00
-- url     : https://prove2.me/theorems/03a04eb1-7ea1-57da-8552-8f39650606c0
-- title:
--   Lemma (Appendix A, existence of limits) — a nonnegative, linearly bounded, superadditive $c_n$ has $\lim c_n/n$
-- statement:
--   Let $c_1,c_2,\dots$ be real numbers with $c_n\ge0$, $c_n\le kn$ for some $k\ge0$, and $c_m+c_n\le c_{m+n}$ for all $m,n\ge1$. Then $\lim_{n\to\infty}c_n/n$ exists and is finite.
--
--   Differences from the source:
--   - encoding: a sequence c_1, c_2, ... and 'for some k >= 0' → c : ℕ → ℝ with hypotheses only for indices >= 1 (c 0 unconstrained) and an explicit k with 0 <= k; reason: Lean sequences start at 0; the hypotheses are the paper's for its sequence
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Lemma (Appendix A, existence of limits), p. 25

import Mathlib

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Appendix A, Lemma (existence of limits), p. 25: if `c₁, c₂, …` is a nonnegative sequence with
`cₙ ≤ k n` for some `k ≥ 0` and `c_m + c_n ≤ c_{m+n}` for all `m, n ≥ 1`, then `lim_n cₙ / n` exists
and is finite. (The value `c 0` is not part of the sequence and is unconstrained.) -/
theorem limits_exist (c : ℕ → ℝ) (k : ℝ) (hk : 0 ≤ k) (hnn : ∀ n, 1 ≤ n → 0 ≤ c n)
    (hle : ∀ n, 1 ≤ n → c n ≤ k * n)
    (hsup : ∀ m n, 1 ≤ m → 1 ≤ n → c m + c n ≤ c (m + n)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => c n / n) atTop (𝓝 L) := by sorry

end BNSNoisyChannel
