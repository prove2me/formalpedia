-- Prove2me | Theorems.hex_21.hex_6c.Thm_HiddenCodeSampling_lemma_D_1
-- name    : HiddenCodeSampling.lemma_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:49.33549+00:00
-- url     : https://prove2.me/theorems/216c083b-cd60-5d8d-85c3-cf47ec53aed7
-- title:
--   Lemma D.1 — MeanTest bounds the syndrome collision mass $\sum_s w_s^2\le r(1+n\tau^2)/(n+1)$
-- statement:
--   Let $n=k+m$, $r=2^k$, and let $T_X\in\mathbb F_2^{n\times n}$ be invertible, with syndrome map $x\mapsto s$ (the last $m$ bits of $T_Xx$, so that $s=H_Xx$ and $|\ker H_X|=r$). For every $\tau$ and every nonempty batch $x_1,\dots,x_M\in\mathbb F_2^n$ passing MeanTest, i.e. $\big|\frac1M\sum_i(-1)^{z\cdot x_i}\big|\le\tau$ for every $z$ with $1\le|z|\le2$, the fractions $w_s$ of samples with syndrome $s$ satisfy
--
--   $$
--   \sum_s w_s^2\ \le\ \frac{r(1+n\tau^2)}{n+1}. \qquad (90)
--   $$
--
--   MeanTest thus forces the submitted samples to spread over many syndromes; this is the first ingredient of the soundness bounds of Theorem 6.1 and Eq. (71), (73).
--
--   Differences from the source:
--   - encoding: $n$ physical qubits → $n=k+m$; raw strings `Fin (k+m) → ZMod 2`, $T_X\in GL_{k+m}(\mathbb F_2)$, $\ell$ = first $k$ and $s$ = last $m$ bits of $T_Xx$; reason: $C_X=T_X^{-1}(\mathbb F_2^k\times 0)$ is determined by $T_X$, and every invertible $T_X$ arises from some independent $a_1,\dots,a_k$
--   - generalization: Section 6's $k\ge1$, $n>k$ and the tolerance $\tau$ of MeanTest → every $k,m\in\mathbb N$ (including $k=0$ and $m=0$) and every real $\tau$; reason: the proof (Markov on $Y_d$ and a union bound over the $r$ elements of $\ker H_X$) uses none of these restrictions; the source's instances ($k\ge1$, $m\ge1$, $\tau>0$) are special cases
--   - encoding: a batch of $M$ samples → a batch of $M\ge 1$ samples; reason: MeanTest's empirical means and PeakVerification's fraction are undefined for an empty batch
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Appendix D.2, p. 42 (PDF 42), Lemma D.1, Eq. (90)

import Mathlib
import Definitions.hex_50.hex_c3.Def_HiddenCodeSampling_FourierFishing

namespace HiddenCodeSampling

/-- **Lemma D.1** (arXiv:2510.05262v2, Appendix D.2, p. 42). For every invertible `T_X` and every
nonempty batch `x_1, …, x_M ∈ 𝔽₂ⁿ` (`n = k + m`) passing MeanTest with tolerance `τ` (checks of
weight one and two), the fractions `w_s` of samples with syndrome `s` satisfy
`∑_s w_s² ≤ r(1 + nτ²)/(n + 1)` with `r = 2^k = |ker H_X|` (90). -/
theorem lemma_D_1 (k m M : ℕ) (hM : 1 ≤ M) (τ : ℝ) (T : GL (Fin (k + m)) (ZMod 2))
    (xs : Fin M → RawVec k m) (hmean : MeanTest12 τ xs) :
    ∑ s : Fin m → ZMod 2,
        (((Finset.univ.filter fun i => syndOf T (xs i) = s).card : ℝ) / (M : ℝ)) ^ 2
      ≤ (2 : ℝ) ^ k * (1 + ((k + m : ℕ) : ℝ) * τ ^ 2) / (((k + m : ℕ) : ℝ) + 1) := by sorry

end HiddenCodeSampling
