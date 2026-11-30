-- Prove2me | Theorems.hex_43.hex_e0.Thm_ExactDynamicSSSP_ExpectedUpdate_window_totalHop
-- name    : ExactDynamicSSSP.ExpectedUpdate.window_totalHop
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:30:48.652164+00:00
-- url     : https://prove2.me/theorems/43e05e90-568e-53ca-8eaf-9aac72d6fa3e
-- title:
--   Total hop count in the critical window: $A_j=O_a(n/\log n)$
-- statement:
--   With $A_j=\mathbb E_j\sum_xH_x$ the expected total hop count of the certified shortest-path tree under $\mathcal G_{n,j}$ with independent $U[0,C)$ weights:
--
--   **Claim.** For every fixed $C>0$ and $a\ge0$ there are $K>0$ and $n_0$ such that for all $n\ge n_0$, all $s$ and all $j$ with $3n/4\le j\le\min(N,\,n+an^{2/3})$,
--
--   $$A_j\le\frac{K\,n}{\log n}.$$
--
--   In the critical window this makes $\frac{\log n}{j}A_j$ and $A_{j-1}/n$ bounded, which is what Theorem 6.3 needs.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, proof of Theorem 6.3, eqs. (19)–(20), p. 11 (the paper obtains $A_j=n^{2/3+o(1)}$; $O(n/\log n)$ suffices)

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Total hop count in the critical window: for fixed `a ≥ 0`, uniformly for
`3n/4 ≤ j ≤ n + a n^{2/3}`, `A_j = 𝔼_j Σ_x H_x = O_a(n / log n)`. -/
theorem window_totalHop (C : ℝ) (hC : 0 < C) (a : ℝ) (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (s : Fin n) (j : ℕ),
      3 * (n : ℝ) / 4 ≤ j → (j : ℝ) ≤ n + a * (n : ℝ) ^ ((2 : ℝ) / 3) → j ≤ numPairs n →
        totalHop n C s j ≤ ENNReal.ofReal (K * n / Real.log n) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
