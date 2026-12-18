-- Prove2me | Theorems.hex_04.hex_72.Thm_WinningLimitAverage_manyVotersThresholds
-- name    : WinningLimitAverage.manyVotersThresholds
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:39.635051+00:00
-- url     : https://prove2.me/theorems/04726b1e-6cac-5480-9cf9-4f501adfcc90
-- title:
--   Proposition A.1 — thresholds $k/(k+1)$ and $1/2$ for fixed $m$ as $n\to\infty$ (corrected: $k\le m$, resp. $m\ne k$)
-- statement:
--   For all constants $k\in\mathbb N^+$, $\alpha\in[0,1]$ and every $m\in\mathbb N^+$, as $n\to\infty$:
--   1. if $k\le m$ and $\alpha<\frac{k}{k+1}$, then $\Pr_{\mathrm{IC}(n,m)}[\text{an }\alpha\text{-winning }k\text{-committee exists}]\to1$;
--   2. if $m\ne k$ and $\alpha>\frac{k}{k+1}$, then $\Pr_{\mathrm{IC}(n,m)}[\text{an }\alpha\text{-winning }k\text{-committee exists}]\to0$;
--   3. if $k\le m$ and $\alpha<\frac12$, then $\Pr_{\mathrm{IC}(n,m)}[\text{an }\alpha\text{-dominating }k\text{-committee exists}]\to1$;
--   4. if $m\ne k$ and $\alpha>\frac12$, then $\Pr_{\mathrm{IC}(n,m)}[\text{an }\alpha\text{-dominating }k\text{-committee exists}]\to0$.
--
--   Differences from the source:
--   - correction: every m ∈ ℕ⁺, no relation between k and m → k ≤ m in the two limit-1 clauses, m ≠ k in the two limit-0 clauses; reason: for m < k no k-committee exists and both probabilities are 0 (contradicting clauses 1 and 3 but satisfying clauses 2 and 4); for m = k the committee [m] has no outsider, so it is α-winning and α-dominating for every α and both probabilities are 1 (contradicting clauses 2 and 4, e.g. α = 1); all four boundary computations are proved in Solutions/verification/WinningLimitAverage_sanity.lean; the printed proof covers the nontrivial k < m case
--   - reading: "an α-winning (α-dominating) committee exists" → a committee of exactly k members exists (winningProb α k n m, dominatingProb α k n m); reason: k is quantified in the statement and the proof fixes committees of k candidates; without a size the committee [m] always qualifies
--   - encoding: profiles of n voters over candidates [m]; IC(n,m) draws each ranking i.i.d. uniformly from the m! orders → Profile n m = Fin n → Perm (Fin m) (position maps, 0 = best); icProb = (number of profiles in the event)/(m!)^n; reason: the product of n uniform distributions on Perm(m) is the uniform distribution on the (m!)^n profiles; same instances
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Proposition A.1, printed p. 39, PDF 40

import Mathlib
import Definitions.hex_78.hex_b3.Def_WinningLimitAverage_ImpartialCulture

namespace WinningLimitAverage

open Filter Topology

/-- **Proposition A.1** (arXiv:2602.04815v1, printed p. 39, PDF 40), corrected on the candidate
count. For all constants `k ∈ ℕ⁺`, `α ∈ [0, 1]` and every `m ∈ ℕ⁺`, with `n → ∞`:
1. if `k ≤ m` and `α < k/(k+1)`, `Pr_{IC(n,m)}[an α-winning k-committee exists] → 1`;
2. if `m ≠ k` and `α > k/(k+1)`, `Pr_{IC(n,m)}[an α-winning k-committee exists] → 0`;
3. if `k ≤ m` and `α < 1/2`, `Pr_{IC(n,m)}[an α-dominating k-committee exists] → 1`;
4. if `m ≠ k` and `α > 1/2`, `Pr_{IC(n,m)}[an α-dominating k-committee exists] → 0`.

**Formalization Note** The printed proposition has no condition linking `k` and `m`. For `m < k`
no `k`-committee exists (the probabilities are `0`, against clauses 1 and 3, while clauses 2 and
4 remain true); for `m = k` the committee `[m]` has no outsider and is `α`-winning and
`α`-dominating for every `α` (the probabilities are `1`, against clauses 2 and 4). Thus the exact
repair is `k ≤ m` for the limit-`1` clauses and `m ≠ k` for the limit-`0` clauses. The printed
proof covers the nontrivial `k < m` case. -/
theorem manyVotersThresholds (k : ℕ) (hk : 0 < k) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ)
    (hm : 0 < m) :
    (k ≤ m → α < (k : ℝ) / (k + 1) →
        Tendsto (fun n : ℕ => winningProb α k n m) atTop (𝓝 1)) ∧
      (m ≠ k → (k : ℝ) / (k + 1) < α →
        Tendsto (fun n : ℕ => winningProb α k n m) atTop (𝓝 0)) ∧
      (k ≤ m → α < 1 / 2 →
        Tendsto (fun n : ℕ => dominatingProb α k n m) atTop (𝓝 1)) ∧
      (m ≠ k → 1 / 2 < α →
        Tendsto (fun n : ℕ => dominatingProb α k n m) atTop (𝓝 0)) := by sorry

end WinningLimitAverage
