-- Prove2me | Theorems.hex_3e.hex_75.Thm_FoundationsML_MultiClass_relative_chernoff_lower_tail
-- name    : FoundationsML.MultiClass.relative_chernoff_lower_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:24.503015+00:00
-- url     : https://prove2.me/theorems/3e753063-8468-5dd1-8cfa-9049a6788a5e
-- title:
--   Relative Chernoff lower tail $\Pr[\sum_i X_i\le(1-\gamma)pm]\le e^{-mp\gamma^2/2}$ (Mansour–McAllester, Lemma 5)
-- statement:
--   This is the relative (multiplicative) Chernoff bound for the lower tail, stated as Lemma 5 of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000).
--
--   Let $X_1,\dots,X_m$ be independent random variables with values in $[0,1]$ and common mean $p=\mathbb E[X_i]$; for example, i.i.d. Boolean variables with $\Pr[X_i=1]=p$. Then for every $\gamma\in[0,1]$,
--   $$
--   \Pr\Bigl[\sum_{i=1}^mX_i\le(1-\gamma)\,p\,m\Bigr]\le e^{-mp\gamma^2/2}.
--   $$
--
--   The bound is relative: the deviation $\gamma pm$ is measured as a fraction of the mean $pm$, which makes it much sharper than the additive Chernoff–Hoeffding bound when $p$ is small. With $\gamma=\sqrt{2\ln(1/\delta)/(pm)}$ it yields $p\le\hat p+\sqrt{2p\ln(1/\delta)/m}$ with probability at least $1-\delta$. Inverted in terms of $\hat p$, this is Lemma 6 of the source, which controls the reach probabilities of the nodes of a decision tree.
--
--   **Formalization Note** The variables are a family `X : Fin m → Ω → ℝ` on a probability space, mutually independent (`iIndepFun`), with values in $[0,1]$ and equal integrals $p$. This contains the Boolean i.i.d. case of the source. For $m=0$ the bound is trivial.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 4, Lemma 5 (relative Chernoff bound), p. 72

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset in
theorem relative_chernoff_lower_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (X : Fin m → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hX01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hp : ∀ i, ∫ ω, X i ω ∂P = p)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    P.real {ω | ∑ i, X i ω ≤ (1 - γ) * p * m} ≤ Real.exp (-(m * p * γ ^ 2) / 2) := by sorry

end FoundationsML.MultiClass
