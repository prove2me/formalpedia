-- Prove2me | Theorems.hex_39.hex_ff.Thm_BudgetWelfare_proposition_9_greedy_utildecomp_lower
-- name    : BudgetWelfare.proposition_9_greedy_utildecomp_lower
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:24.193514+00:00
-- url     : https://prove2.me/theorems/39ff06e6-cf78-5d48-a511-ee9ebbe83edb
-- title:
--   Proposition 9 — the ratio of Theorem 5 is at least $2 - 6/(n+4) - \delta$, hence tends to 2
-- statement:
--   **Proposition 9.** For every even $n \ge 4$ and every $\delta > 0$ there exists a profile with $n$ voters such that UtilDecomp achieves at least $2 - \frac{6}{n+4} - \delta$ times the welfare that GreedyDecomp achieves. In particular, this ratio can be made arbitrarily close to $2$ as $n$ grows: for every $\varepsilon > 0$ there is $N$ such that every even $n \ge \max(N, 4)$ has a profile with $n$ voters with ratio at least $2 - \varepsilon$.
--
--   "UtilDecomp achieves at least $c$ times" is written as the existence of a decomposable allocation $a$ with $w(a) \ge c \cdot w(\mathrm{GreedyDecomp}(P))$.
--
--   Differences from the source:
--   - encoding: UtilDecomp achieves at least c times the welfare of GreedyDecomp → some decomposable a has w(a) ≥ c · w(GreedyDecomp(P)); reason: equivalent: UtilDecomp's welfare is the maximum over decomposable allocations; ratio cross-multiplied
--   - reading: "this ratio can be made arbitrarily close to 2 as n grows" → ∀ ε > 0, ∃ N, every even n ≥ N (and ≥ 4) has a profile with n voters and ratio ≥ 2 − ε; reason: the limit statement of the sentence; it follows from the first clause
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 9, p. 35 (PDF p. 36)

import Mathlib
import Definitions.hex_2d.hex_3f.Def_BudgetWelfare_GreedyDecomp
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Proposition 9** (arXiv:2602.23027v2, p. 35, PDF p. 36): for every even `n ≥ 4` and every
`δ > 0` there is a profile with `n` voters on which UtilDecomp achieves at least
`2 − 6/(n+4) − δ` times the welfare that GreedyDecomp achieves. In particular, this ratio can be
made arbitrarily close to `2` as `n` grows.

"UtilDecomp achieves at least `c` times" is written as: some decomposable allocation `a` has
`w(a) ≥ c · w(GreedyDecomp(P))` (UtilDecomp's welfare is the maximum over decomposable
allocations). -/
theorem proposition_9_greedy_utildecomp_lower :
    (∀ n : ℕ, 4 ≤ n → Even n → ∀ δ : ℝ, 0 < δ →
      ∃ m : ℕ, 2 ≤ m ∧ ∃ P : Profile n m, ∃ a : Fin m → ℝ, IsDecomposable P a ∧
        (2 - 6 / ((n : ℝ) + 4) - δ) * welfare P (greedyDecomp P) ≤ welfare P a) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n → Even n →
      ∃ m : ℕ, 2 ≤ m ∧ ∃ P : Profile n m, ∃ a : Fin m → ℝ, IsDecomposable P a ∧
        (2 - ε) * welfare P (greedyDecomp P) ≤ welfare P a) := by sorry

end BudgetWelfare
