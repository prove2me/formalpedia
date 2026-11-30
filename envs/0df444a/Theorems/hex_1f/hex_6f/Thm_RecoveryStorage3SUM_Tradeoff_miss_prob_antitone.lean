-- Prove2me | Theorems.hex_1f.hex_6f.Thm_RecoveryStorage3SUM_Tradeoff_miss_prob_antitone
-- name    : RecoveryStorage3SUM.Tradeoff.miss_prob_antitone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:56.833236+00:00
-- url     : https://prove2.me/theorems/1f6f949e-3c85-5418-9108-b0e165a71677
-- title:
--   Lemma 4.1: the miss probability $\binom bm/\binom am$ is nonincreasing in $m$
-- statement:
--   The miss probability in Lemma 4.1 (p.10) does not increase with the sample size.
--
--   Let $b\le a$ and $m$ be natural numbers. Then
--
--   $$\binom b{m+1}\binom am\ \le\ \binom bm\binom a{m+1},\qquad\text{i.e.}\qquad \frac{\binom b{m+1}}{\binom a{m+1}}\le\frac{\binom bm}{\binom am}\quad(m+1\le a).$$
--
--   The ratio $\binom bm/\binom am$ is the probability that a uniformly random $m$-element sample of an $a$-element universe avoids a fixed set of $a-b$ elements. In Lemma 4.1 these are the $\mathrm{count}(c)$ witnesses of a heavy value $c$ among the $n$ indices, so enlarging the sample $R$ beyond $3n^{1-\delta}$ can only increase the probability that every heavy value is marked.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (sample R of size 3n^{1-δ} marks every heavy value w.h.p.), p.10; monotonicity in the sample size

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Monotonicity of the miss probability of Lemma 4.1 (p.10) in the sample size: for `b ≤ a`,
`C(b, m+1) · C(a, m) ≤ C(b, m) · C(a, m+1)`, i.e. `C(b, m+1)/C(a, m+1) ≤ C(b, m)/C(a, m)` whenever
the denominators are positive. A larger sample misses a fixed witness set less often. -/
theorem miss_prob_antitone (a b m : ℕ) (hb : b ≤ a) :
    b.choose (m + 1) * a.choose m ≤ b.choose m * a.choose (m + 1) := by sorry

end RecoveryStorage3SUM.Tradeoff
