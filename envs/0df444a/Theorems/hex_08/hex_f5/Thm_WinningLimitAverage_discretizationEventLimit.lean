-- Prove2me | Theorems.hex_08.hex_f5.Thm_WinningLimitAverage_discretizationEventLimit
-- name    : WinningLimitAverage.discretizationEventLimit
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:30.608071+00:00
-- url     : https://prove2.me/theorems/08f5f33c-6b74-5275-89d6-8714966c32ad
-- title:
--   Lemma 4.5 — $\lim_{m\to\infty}\Pr[A_{\mathrm D}]=1$ (corrected: $n\ge2$)
-- statement:
--   For $n\ge2$ voters and a score matrix $\mathbf S\sim\mathrm{Unif}[0,1]^{n\times m}$, let $A_{\mathrm D}$ be the event that for each candidate $a\in[m]$ there is $\beta\in\mathrm{DS}$ with
--   $$B(\beta)>\Big(\frac{2\ln m}{m}\Big)^{\frac{n^4-1}{n^4}}\quad\text{and}\quad|\{v\in[n]: s_{v,a}<\beta_v\}|=n.$$
--   Then $\lim_{m\to\infty}\Pr[A_{\mathrm D}]=1$.
--
--   Differences from the source:
--   - correction: every number n of voters → 2 ≤ n; reason: at n = 1, B(β) = (1−β_1)^0 = 1 and (2 ln m/m)^0 = 1, so B(β) > 1 fails and Pr[A_D] = 0 for every m ≥ 1 (proved in Solutions/verification/WinningLimitAverage_sanity.lean); the proof (printed p. 29) uses B(a)^{n/(n−1)} and the lemma is only applied for large n in Theorem 4.1
--   - encoding: S = (s_{v,a}) ∼ Unif[0,1]^{n×m} → scoreMeasure n m = product of n·m copies of Lebesgue measure restricted to [0,1]; voters Fin n, candidates Fin m; reason: same law; indices shifted to 0-based
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Lemma 4.5, printed p. 25, PDF 26 (proof printed pp. 27–30)

import Mathlib
import Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents

namespace WinningLimitAverage

open Filter Topology

/-- **Lemma 4.5** (arXiv:2602.04815v1, printed p. 25, PDF 26), corrected to `n ≥ 2`. For a score
matrix `S ∼ Unif[0,1]^{n×m}`, `lim_{m→∞} Pr[A_D] = 1`.

**Formalization Note** At `n = 1` the printed lemma fails: `B(β) = (1 − β_1)^0 = 1` and
`(2 ln m/m)^0 = 1`, so `B(β) > 1` never holds and `Pr[A_D] = 0` for every `m ≥ 1`. The proof
(printed pp. 27–29) divides by `n − 1`; the lemma is only used for large `n` (Theorem 4.1). -/
theorem discretizationEventLimit (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => scoreProb n m (eventAD n m)) atTop (𝓝 1) := by sorry

end WinningLimitAverage
