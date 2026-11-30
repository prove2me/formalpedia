-- Prove2me | Theorems.hex_12.hex_56.Thm_RecoveryStorage3SUM_Tradeoff_miss_prob_union
-- name    : RecoveryStorage3SUM.Tradeoff.miss_prob_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:59:01.103734+00:00
-- url     : https://prove2.me/theorems/12567a19-e1f0-58ef-aed2-e5a09281a556
-- title:
--   Lemma 4.1 sharpness: $\binom bm/\binom am\ge1-m(a-b)/(a-m+1)$
-- statement:
--   A union-bound-type lower bound for the miss probability in Lemma 4.1 (p.10).
--
--   Let $m\le b\le a$ be natural numbers. A uniformly random $m$-element subset of an $a$-element universe avoids a fixed set of $a-b$ elements with probability $\binom bm/\binom am$, and
--
--   $$\frac{\binom bm}{\binom am}\ \ge\ 1-\frac{m\,(a-b)}{a-m+1}.$$
--
--   In Lemma 4.1 the sample $R$ ($m=|R|$) must hit a witness of each frequent target $c$ ($a-b=\mathrm{count}(c)$, $a=n$). The bound shows that a sample with $|R|\cdot\mathrm{count}(c)=o(n)$ misses all witnesses of $c$ with probability $1-o(1)$. So the threshold $|R|\approx n/\mathrm{count}(c)$ in the analysis is necessary, not an artifact of the proof.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (miss probability (1 - count(c)/n)^{|R|}), p.10; Bernoulli lower bound

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Union-bound form of the miss probability lower bound (Lemma 4.1, p.10): a uniformly random
`m`-subset of an `a`-element universe avoids a fixed set of `a - b` elements with probability
`C(b, m) / C(a, m) ≥ 1 - m (a - b) / (a - m + 1)`. -/
theorem miss_prob_union (a b m : ℕ) (hb : b ≤ a) (hm : m ≤ b) :
    1 - (m : ℝ) * ((a : ℝ) - b) / ((a : ℝ) - m + 1) ≤ (b.choose m : ℝ) / (a.choose m : ℝ) := by sorry

end RecoveryStorage3SUM.Tradeoff
