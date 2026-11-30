-- Prove2me | Theorems.hex_45.hex_fb.Thm_SubsetSumPartialMatch_SubsetSum_reduction_preprocess
-- name    : SubsetSumPartialMatch.SubsetSum.reduction_preprocess
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:55:08.99697+00:00
-- url     : https://prove2.me/theorems/45fbc79c-1bbf-47f7-ab6e-5a5b4139bb3f
-- title:
--   Theorem 2.2, deterministic first phase: few distinct sums or continue
-- statement:
--   This is the deterministic first phase of the algorithm of Theorem 2.2.
--
--   Let $0<\xi\le\tfrac14$ and $\varepsilon>0$ be rational, and let $N_0$ be any natural number. Write $n'=6\lceil n/6\rceil$, pad an instance $(z,\tau)$ with zeros to length $n'$, and let $N_{\mathrm{sum}}$ be the number of distinct subset sums of the first $n'/3$ padded entries. There is one deterministic program which, on every instance $(z,\tau)$, does exactly one of the following:
--   1. outputs *no solution*, and the instance has no solution;
--   2. outputs a valid witness $c$;
--   3. outputs the continuation words $(2,u,n'/6+1,n'^2)$, where $2^u$ is the hash modulus of the padded instance, and this happens only when $n\ge N_0$ and
--   $$N_{\mathrm{sum}}>2^{(1-2\xi/3)n'/3}.$$
--   Moreover, for every input-length envelope $B$ of size $2^{o(n)}$, on all instances with $n$ large and input length at most $B(n)$ the program uses
--   $$O\bigl(2^{(1/2-\xi/9+\varepsilon)n}\bigr)$$
--   bit operations.
--
--   In the source this phase enumerates the prefix sums, determines $N_{\mathrm{sum}}$, and in the few-distinct-sums case solves the instance exactly by the meet-in-the-middle procedure of Austrin, Kaski, Koivisto and Nederlof, in time $2^{o(n)}2^{n/2}\sqrt{N_{\mathrm{sum}}/2^{n/3}}\le2^{(1/2-\xi/9)n+o(n)}$. Instances below the threshold $N_0$ may be solved by brute force, since the time bound only concerns large $n$. The randomized second phase handles the continuation case.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, p. 10 (padding to 6 | n), p. 11 (enumerate the 2^{n/3} prefix sums, N_sum, the few-distinct-sums procedure [AKKN16, Lemma 3.2] with meet-in-the-middle [HS74] when N_sum ≤ 2^{(1-2ξ/3)n/3}), p. 15 (its time 2^{(1/2-ξ/9)n+o(n)}).

import Mathlib
import Definitions.hex_28.hex_c1.Def_SubsetSumPartialMatch_SubsetSum_Thm22Iface

namespace SubsetSumPartialMatch.SubsetSum

/-- The deterministic first phase of the algorithm of Theorem 2.2 (pp. 10–11, 15). For rational
`0 < ξ ≤ 1/4`, `ε > 0` and any threshold `N₀`, one deterministic program, on every instance,
either decides it exactly (it answers `no solution` only on no-instances, or outputs a valid
witness), or outputs `contWords z τ` = `[2, u, n'/6+1, n'^2]`, and the latter only when `n ≥ N₀`
and the padded instance has many distinct prefix sums. For every input-length envelope its cost
is `O(2^{(1/2-ξ/9+ε)n})`. (Below `N₀` it may brute force; it enumerates the `2^{n'/3}` prefix sums
to find `N_sum`, and in the few-sums case runs the meet-in-the-middle procedure of [AKKN16,
Lemma 3.2].) -/
theorem reduction_preprocess (ξ ε : ℚ) (hξ : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ P : Program, Deterministic P ∧
      (∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ),
        (Outputs P blankTape (instanceWords z τ) noSolutionWords ∧ ∀ c, ¬ IsSolution z τ c) ∨
        (∃ c, IsSolution z τ c ∧ Outputs P blankTape (instanceWords z τ) (solutionWords c)) ∨
        (Outputs P blankTape (instanceWords z τ) (contWords z τ) ∧ N₀ ≤ n ∧
          ManySums (ξ : ℝ) z)) ∧
      ∀ B : ℕ → ℕ, IsSubexpEnvelope B → ∃ (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ n ≥ N, ∀ (z : Fin n → ℤ) (τ : ℤ), instanceBits z τ ≤ B n →
          CostWithin P blankTape (instanceWords z τ)
            (C * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ)) * n)) := by sorry

end SubsetSumPartialMatch.SubsetSum
