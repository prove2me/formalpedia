-- Prove2me | Theorems.hex_34.hex_3e.Thm_RecoveryStorage3SUM_Tradeoff_sample_miss_lower
-- name    : RecoveryStorage3SUM.Tradeoff.sample_miss_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:27:48.16968+00:00
-- url     : https://prove2.me/theorems/343eeb94-4587-537f-8973-5a27a330a0fe
-- title:
--   Lemma 4.1 sharpness: $\Pr[R\cap W=\emptyset]\ge1-m|W|/(N-m+1)$
-- statement:
--   A lower bound for the probability that the random sample of Lemma 4.1 (p.10) misses a set of witnesses, stated on the family of samples itself.
--
--   Let $W\subseteq U$ be finite sets with $|U|=N$ and $|W|=w$, and let $m$ satisfy $m+w\le N$. For a uniformly random $m$-element subset $R\subseteq U$,
--
--   $$\Pr[R\cap W=\emptyset]=\frac{\bigl|\{R\subseteq U:\ |R|=m,\ R\cap W=\emptyset\}\bigr|}{\binom Nm}\ \ge\ 1-\frac{m\,w}{N-m+1}.$$
--
--   In Lemma 4.1 ($N=n$, $W$ the $\mathrm{count}(c)$ witnesses of a value $c$, $m=|R|$), this complements the upper bound $(1-\mathrm{count}(c)/n)^{|R|}$. A sample with $|R|\,\mathrm{count}(c)=o(n)$ leaves $c$ unmarked with probability $1-o(1)$. So marking every value with $\mathrm{count}(c)\ge n^{\delta}\log^2 n$ requires $|R|=\Omega(n^{1-\delta}/\log^2n)$, which matches the paper's choice $|R|=3n^{1-\delta}$ up to the logarithmic factor.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (R of size 3n^{1-δ} contains a witness of every heavy value w.h.p.), p.10; lower bound on the miss probability

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lower bound for the probability that the sample `R` of Lemma 4.1 (p.10) misses a witness set
`W ⊆ U`, stated on the actual family of samples: if `m + |W| ≤ |U|`, then the fraction of
`m`-subsets `R` of `U` with `R ∩ W = ∅` is at least `1 - m |W| / (|U| - m + 1)`. -/
theorem sample_miss_lower {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ)
    (hm : m + W.card ≤ U.card) :
    1 - (m : ℝ) * W.card / ((U.card : ℝ) - m + 1) ≤
      (((U.powersetCard m).filter (fun R => R ∩ W = ∅)).card : ℝ) / (U.card.choose m : ℝ) := by sorry

end RecoveryStorage3SUM.Tradeoff
