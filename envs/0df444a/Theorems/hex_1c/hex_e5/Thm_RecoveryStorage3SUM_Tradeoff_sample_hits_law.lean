-- Prove2me | Theorems.hex_1c.hex_e5.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_law
-- name    : RecoveryStorage3SUM.Tradeoff.sample_hits_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:22:05.168333+00:00
-- url     : https://prove2.me/theorems/1ce572b0-1069-520e-b8b4-024ebeba8884
-- title:
--   Lemma 4.1: $\#\{R:|R\cap W|=j\}=\binom wj\binom{N-w}{m-j}$
-- statement:
--   The exact (hypergeometric) law of the number of witnesses in the random sample of Lemma 4.1 (p.10).
--
--   Let $W\subseteq U$ be finite sets with $|U|=N$ and $|W|=w$, and let $j\le m$ be natural numbers. Then the number of $m$-element subsets $R\subseteq U$ containing exactly $j$ elements of $W$ is
--
--   $$\bigl|\{R\subseteq U:\ |R|=m,\ |R\cap W|=j\}\bigr|=\binom wj\binom{N-w}{m-j}.$$
--
--   Equivalently, for a uniformly random $m$-subset, $\Pr[|R\cap W|=j]=\binom wj\binom{N-w}{m-j}\big/\binom Nm$. In Lemma 4.1 ($N=n$, $W$ the $\mathrm{count}(c)$ witnesses of a value $c$, $m=|R|$), this is the distribution of the number of witnesses of $c$ in the sample. The case $j=0$ is the probability $\binom{n-\mathrm{count}(c)}{|R|}/\binom n{|R|}$ that $c$ stays unmarked, which the paper bounds by $(1-\mathrm{count}(c)/n)^{|R|}$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 ('Since R is a uniformly random subset of A of size |R|, the probability that it contains none of them ...'), p.10; exact hypergeometric law

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Exact (hypergeometric) law of the number of witnesses in the sample `R` of Lemma 4.1 (p.10):
for `W ⊆ U` and `j ≤ m`, exactly `C(|W|, j) · C(|U| - |W|, m - j)` of the `m`-subsets `R` of `U`
contain exactly `j` elements of `W`. -/
theorem sample_hits_law {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m j : ℕ)
    (hj : j ≤ m) :
    ((U.powersetCard m).filter (fun R => (R ∩ W).card = j)).card =
      W.card.choose j * (U.card - W.card).choose (m - j) := by sorry

end RecoveryStorage3SUM.Tradeoff
