-- Prove2me | Theorems.hex_23.hex_fd.Thm_FoundationsML_MultiClass_margin_bound_data_dependent_scale
-- name    : FoundationsML.MultiClass.margin_bound_data_dependent_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:02.033536+00:00
-- url     : https://prove2.me/theorems/23fd1d9a-3a22-5f4a-95d7-1f01f8f9fdb8
-- title:
--   Margin bound uniform over the scale $\delta\in(0,1]$: $P\{f\le0\}\le P_n\varphi(f/\delta)+\frac{8L}{\delta}R_n(\mathcal F)+\sqrt{\log\log_2(2/\delta)/n}+t/\sqrt n$ (KP Thm 2)
-- statement:
--   This is Theorem 2 of Koltchinskii and Panchenko: the margin bound in which the margin scale $\delta$ is chosen after seeing the data, for both the Rademacher and the Gaussian complexity.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $X_1,\dots,X_n$ ($n\ge1$) i.i.d. with law $P$, and $P_n$ their empirical measure. Let $\mathcal F$ be a countable class of measurable functions $f:S\to\mathbb R$ with $\sup_{f\in\mathcal F}\sup_x|f(x)|<\infty$. Write
--   $$
--   R_n(\mathcal F)=\mathbb E\sup_{f\in\mathcal F}\Big|\frac1n\sum_{i=1}^n\varepsilon_if(X_i)\Big|,\qquad G_n(\mathcal F)=\mathbb E\sup_{f\in\mathcal F}\Big|\frac1n\sum_{i=1}^ng_if(X_i)\Big|
--   $$
--   for its Rademacher and Gaussian complexities, with i.i.d. signs $\varepsilon_i$, respectively standard Gaussians $g_i$, independent of the sample. Let $\varphi:\mathbb R\to\mathbb R$ be nonincreasing, Lipschitz with constant $L(\varphi)$, and $\varphi\ge\mathbf 1_{(-\infty,0]}$. Then for every $t>0$:
--
--   1. $$\mathbb P\Big\{\exists f\in\mathcal F:\ P\{f\le0\}>\inf_{\delta\in(0,1]}\Big[P_n\varphi\big(\tfrac f\delta\big)+\frac{8L(\varphi)}\delta R_n(\mathcal F)+\Big(\frac{\log\log_2(2\delta^{-1})}n\Big)^{1/2}\Big]+\frac t{\sqrt n}\Big\}\le2e^{-2t^2};$$
--   2. $$\mathbb P\Big\{\exists f\in\mathcal F:\ P\{f\le0\}>\inf_{\delta\in(0,1]}\Big[P_n\varphi\big(\tfrac f\delta\big)+\frac{2\sqrt{2\pi}L(\varphi)}\delta G_n(\mathcal F)+\Big(\frac{\log\log_2(2\delta^{-1})}n\Big)^{1/2}\Big]+\frac{t+2}{\sqrt n}\Big\}\le2e^{-2t^2}.$$
--
--   With $\varphi$ the ramp function, $P_n\varphi(f/\delta)\le P_n\{f\le\delta\}$, the empirical margin distribution at level $\delta$. The theorem thus bounds the generalization error by the empirical margin error plus $8R_n(\mathcal F)/\delta$, uniformly over all margins $\delta\in(0,1]$. This implies the margin bound of Schapire, Freund, Bartlett and Lee for convex combinations of base classifiers.
--
--   **Formalization Note** The infimum over $\delta\in(0,1]$ is `⨅` over the subtype `Set.Ioc 0 1`, and $\log_2$ is `Real.logb 2`. The class is a countable indexed family $(F_j)_{j\in\iota}$ of measurable, uniformly bounded functions; the paper only assumes that $\{f(x):f\in\mathcal F\}$ is bounded for each $x$. The Rademacher expectation over signs is an average over the $2^n$ sign vectors, and $G_n$ is an iterated integral against $\prod_{i<n}\mathcal N(0,1)$ and $P^n$. The outer probability is the product measure $P^n$ of the event, with no measurability assumed.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 2, Theorem 2 (both bounds) and its proof, p. 8 (arXiv version); stated for countable uniformly bounded classes of measurable functions

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem margin_bound_data_dependent_scale {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    let Gn : ℝ := ∫ X, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / δ) + 8 * L / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) ∧
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / δ) +
          2 * Real.sqrt (2 * Real.pi) * L / δ * Gn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + (t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
