-- Prove2me | Theorems.hex_04.hex_6d.Thm_FoundationsML_MultiClass_relative_chernoff_empirical_upper_bound
-- name    : FoundationsML.MultiClass.relative_chernoff_empirical_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:25:36.511906+00:00
-- url     : https://prove2.me/theorems/046d84a0-7431-58ea-a221-8eaf5086a483
-- title:
--   With probability $\ge1-\delta$: $p\le\hat p+\sqrt{2\hat p\ln(1/\delta)/m}+2\ln(1/\delta)/m$ (Mansour–McAllester, Lemma 6)
-- statement:
--   This is Lemma 6 of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000). It is a version of the relative Chernoff bound that depends only on the observed frequency.
--
--   Let $X_1,\dots,X_m$, with $m\ge1$, be independent random variables with values in $[0,1]$ and common mean $p$; for example, i.i.d. Boolean variables with $\Pr[X_i=1]=p$. Let
--   $$
--   \hat p=\frac1m\sum_{i=1}^mX_i
--   $$
--   be the empirical frequency. Then for every $\delta\in(0,1]$,
--   $$
--   \Pr\left[\,p>\hat p+\sqrt{\frac{2\hat p\ln(1/\delta)}{m}}+\frac{2\ln(1/\delta)}{m}\,\right]\le\delta .
--   $$
--   Equivalently, with probability at least $1-\delta$,
--   $$
--   p\le\hat p+\sqrt{\frac{2\hat p\ln(1/\delta)}{m}}+\frac{2\ln(1/\delta)}{m}.
--   $$
--
--   Unlike the relative Chernoff bound $p\le\hat p+\sqrt{2p\ln(1/\delta)/m}$, the right-hand side involves only observed quantities. For small $\hat p$ it is much sharper than the additive bound $\sqrt{\ln(1/\delta)/(2m)}$. The source applies it, via Corollaries 7 and 8, to the probability of reaching each node of a decision tree.
--
--   **Formalization Note** The variables are a family `X : Fin m → Ω → ℝ` on a probability space, mutually independent (`iIndepFun`), with values in $[0,1]$ and equal integrals $p$.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 4, Lemma 6 and its proof via Lemma 5, p. 72

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset in
theorem relative_chernoff_empirical_upper_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (hm : 0 < m) (X : Fin m → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (p : ℝ)
    (hp : ∀ i, ∫ ω, X i ω ∂P = p) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 / (m : ℝ)) * ∑ i, X i ω +
        Real.sqrt (2 * ((1 / (m : ℝ)) * ∑ i, X i ω) * Real.log (1 / δ) / m) +
        2 * Real.log (1 / δ) / m < p} ≤ δ := by sorry

end FoundationsML.MultiClass
