-- Prove2me | Theorems.hex_44.hex_8e.Thm_LearnFairAlloc_lemma_4
-- name    : LearnFairAlloc.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:29.690548+00:00
-- url     : https://prove2.me/theorems/448ecd3f-f51a-5576-b7b6-970cfdd1920b
-- title:
--   Lemma 4 — two-point anti-concentration P[Bin(s,1/2) ∈ {k,k+1}] ≤ 3/4
-- statement:
--   Let $s\ge 2$ and $k\in\{0,1,\dots,s\}$. For $X\sim\mathrm{Binomial}(s,1/2)$, $\Pr[X\in\{k,k+1\}]=\left(\binom{s}{k}+\binom{s}{k+1}\right)2^{-s}\le \frac34$, where $\binom{s}{s+1}=0$.
--
--   Differences from the source:
--   - encoding: $\Pr[X\in\{k,k+1\}]$ for $X\sim\mathrm{Binomial}(s,1/2)$ → $(\binom{s}{k}+\binom{s}{k+1})/2^s$ with `Nat.choose`; reason: this is the binomial probability mass function the proof uses (Appendix D, p. 40, $p_t=\binom{s}{t}2^{-s}$); same quantity.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Lemma 4, p. 23 (PDF 24); proof in Appendix D, p. 40 (PDF 41)

import Mathlib

namespace LearnFairAlloc

/-- Lemma 4 (arXiv:2606.31457v3, p. 23, PDF 24): for `X ∼ Binomial(s, 1/2)` with `s ≥ 2` and every
integer `k ∈ {0, …, s}`, `P[X ∈ {k, k+1}] = (C(s,k) + C(s,k+1)) · 2^{−s} ≤ 3/4`
(`C(s, s+1) = 0`). -/
theorem lemma_4 (s : ℕ) (hs : 2 ≤ s) (k : ℕ) (hk : k ≤ s) :
    ((s.choose k + s.choose (k + 1) : ℕ) : ℝ) / 2 ^ s ≤ 3 / 4 := by sorry

end LearnFairAlloc
