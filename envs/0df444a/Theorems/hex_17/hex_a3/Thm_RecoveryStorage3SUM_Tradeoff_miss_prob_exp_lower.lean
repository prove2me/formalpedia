-- Prove2me | Theorems.hex_17.hex_a3.Thm_RecoveryStorage3SUM_Tradeoff_miss_prob_exp_lower
-- name    : RecoveryStorage3SUM.Tradeoff.miss_prob_exp_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:06:27.753976+00:00
-- url     : https://prove2.me/theorems/17a3af38-a9fd-4f0a-9cb5-8e2264f8e736
-- title:
--   Lemma 4.1 sharpness: $\binom bm/\binom am\ge e^{-m(a-b)/(b-m+1)}$
-- statement:
--   An exponential lower bound for the miss probability in Lemma 4.1 (p.10).
--
--   Let $m\le b\le a$ be natural numbers. A uniformly random $m$-element subset of an $a$-element universe avoids a fixed set of $a-b$ elements with probability
--
--   $$\frac{\binom bm}{\binom am}\ \ge\ \exp\Bigl(-\frac{m\,(a-b)}{b-m+1}\Bigr).$$
--
--   The proof of Lemma 4.1 bounds the probability that the sample $R$ misses every witness of a heavy value $c$ by $(1-\mathrm{count}(c)/n)^{|R|}\le e^{-|R|\,\mathrm{count}(c)/n}$. With $a=n$, $a-b=\mathrm{count}(c)$ and $m=|R|$, the present bound shows that this exponential estimate is tight up to replacing the denominator $n$ by $n-\mathrm{count}(c)-|R|+1$. In particular, when $\mathrm{count}(c)+|R|\le n/2$, the miss probability is at least $e^{-2|R|\mathrm{count}(c)/n}$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (miss probability (1 - count(c)/n)^{|R|} ≤ e^{-|R| count(c)/n}), p.10; matching exponential lower bound

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Exponential lower bound for the miss probability of Lemma 4.1 (p.10): for `m ≤ b ≤ a`,
`C(b, m) / C(a, m) ≥ exp(-m (a - b) / (b - m + 1))`. This matches the upper bound
`(1 - (a-b)/a)^m ≤ exp(-m (a - b) / a)` used in the paper up to the denominator. -/
theorem miss_prob_exp_lower (a b m : ℕ) (hb : b ≤ a) (hm : m ≤ b) :
    Real.exp (-((m : ℝ) * ((a : ℝ) - b) / ((b : ℝ) - m + 1))) ≤
      (b.choose m : ℝ) / (a.choose m : ℝ) := by sorry

end RecoveryStorage3SUM.Tradeoff
