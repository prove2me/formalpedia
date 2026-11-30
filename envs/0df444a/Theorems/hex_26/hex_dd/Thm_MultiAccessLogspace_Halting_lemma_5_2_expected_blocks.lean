-- Prove2me | Theorems.hex_26.hex_dd.Thm_MultiAccessLogspace_Halting_lemma_5_2_expected_blocks
-- name    : MultiAccessLogspace.Halting.lemma_5_2_expected_blocks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:06:35.407046+00:00
-- url     : https://prove2.me/theorems/26dde511-1d7b-51e4-b144-be2c471efac5
-- title:
--   First success of i.i.d. trials: $\mathbb E[N]=1/q$
-- statement:
--   This is the expectation computed in the randomness analysis of the proof of Lemma 5.2.
--
--   Let $X_0,X_1,X_2,\dots$ be independent Boolean random variables with $\Pr[X_i=1]=q$ for every $i$, and let $N\in\mathbb N\cup\{\infty\}$ be the index of the first success counted from $1$. That is, $N>n$ exactly when $X_0=\cdots=X_{n-1}=0$, and $N=\infty$ if there is no success. Then
--
--   $$
--   \mathbb E[N]=\frac1q .
--   $$
--
--   In the source, block $i$ of the random tape is a success when its rank reaches the top value $2t+1$, which has probability $q=\delta^{2t+1}$. Therefore $\mathbb E[N]=(1/\delta)^{2t+1}=2^{\mathrm{poly}(n)}$. Since the algorithm visits at most $\mathrm{poly}(n)\cdot N$ random cells, Markov's inequality bounds its randomness complexity.
--
--   **Formalization Note** $N$ is $\mathbb N_\infty$-valued and characterized by $n<N\iff X_i=0$ for all $i<n$; the expectation is the lower Lebesgue integral of $N$ in $\mathbb R_{\ge0}^\infty$. For $q=0$ both sides are $\infty$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.2, proof of Lemma 5.2, 'Randomness complexity' (PDF p. 12): "We have E[N] = (1/δ)^{2t+1} = 2^{poly(n)}"

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MultiAccessLogspace.Halting

theorem lemma_5_2_expected_blocks {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Bool) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (q : ℝ≥0∞) (hq : ∀ i, P {ω | X i ω = true} = q)
    (N : Ω → ℕ∞) (hN : ∀ ω (n : ℕ), (n : ℕ∞) < N ω ↔ ∀ i < n, X i ω = false) :
    ∫⁻ ω, (N ω : ℝ≥0∞) ∂P = q⁻¹ := by sorry

end MultiAccessLogspace.Halting
