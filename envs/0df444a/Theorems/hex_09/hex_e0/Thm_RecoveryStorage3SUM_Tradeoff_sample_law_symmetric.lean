-- Prove2me | Theorems.hex_09.hex_e0.Thm_RecoveryStorage3SUM_Tradeoff_sample_law_symmetric
-- name    : RecoveryStorage3SUM.Tradeoff.sample_law_symmetric
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:20.39536+00:00
-- url     : https://prove2.me/theorems/09e01641-dbba-5e4c-9f6d-14b916417bfe
-- title:
--   Lemma 4.1: $\binom wj\binom{N-w}{m-j}/\binom Nm=\binom mj\binom{N-m}{w-j}/\binom Nw$
-- statement:
--   The law of the number of sampled witnesses in Lemma 4.1 (p.10) is symmetric in the sample size and the number of witnesses.
--
--   Let $N,w,m,j$ be natural numbers with $w\le N$, $m\le N$, $j\le w$ and $j\le m$. Then
--
--   $$\binom wj\binom{N-w}{m-j}\binom Nw=\binom mj\binom{N-m}{w-j}\binom Nm,\qquad\text{i.e.}\qquad \frac{\binom wj\binom{N-w}{m-j}}{\binom Nm}=\frac{\binom mj\binom{N-m}{w-j}}{\binom Nw}.$$
--
--   The left ratio is the probability that a uniformly random $m$-element sample of an $N$-element universe contains exactly $j$ of $w$ fixed witnesses: the law of $|R\cap W|$ in Lemma 4.1, with $N=n$, $m=|R|$, $w=\mathrm{count}(c)$. The right ratio is the same probability with the roles of the sample and the witness set exchanged. Thus the distribution of the number of sampled witnesses is unchanged when $|R|$ and $\mathrm{count}(c)$ are swapped; the case $j=0$ is the duality of the miss probability.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (uniformly random sample R, count(c) witnesses), p.10; sample/witness symmetry of the hypergeometric law

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Symmetry of the hypergeometric law of the number of sampled witnesses (Lemma 4.1, p.10) under
exchanging the sample size `m` and the number of witnesses `w`: for `w, m ≤ N` and `j ≤ w, m`,
`C(w, j) C(N - w, m - j) C(N, w) = C(m, j) C(N - m, w - j) C(N, m)`, i.e.
`C(w,j)C(N-w,m-j)/C(N,m) = C(m,j)C(N-m,w-j)/C(N,w)`. -/
theorem sample_law_symmetric (N w m j : ℕ) (hw : w ≤ N) (hm : m ≤ N) (hjw : j ≤ w)
    (hjm : j ≤ m) :
    w.choose j * (N - w).choose (m - j) * N.choose w =
      m.choose j * (N - m).choose (w - j) * N.choose m := by sorry

end RecoveryStorage3SUM.Tradeoff
