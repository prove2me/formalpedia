-- Prove2me | Theorems.hex_21.hex_1d.Thm_FoundationsML_MultiClass_margin_bound_data_dependent_scale_geometric
-- name    : FoundationsML.MultiClass.margin_bound_data_dependent_scale_geometric
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:51:00.260457+00:00
-- url     : https://prove2.me/theorems/211d2d04-6570-571d-9d01-3ea9ed098a6f
-- title:
--   Margin bound with constants $4c$ and $\sqrt{2\pi}c$, any $c>1$: $P\{f\le0\}\le P_n\varphi(f/\delta)+\frac{4cL}{\delta}R_n+\sqrt{\log\log_c(c/\delta)/n}+t/\sqrt n$ (KP Remark)
-- statement:
--   This is the Remark after Theorem 2 of Koltchinskii and Panchenko. In the margin bound uniform over the scale $\delta$, the constants $8$ (Rademacher) and $2\sqrt{2\pi}$ (Gaussian) can be replaced by $4c$ and $\sqrt{2\pi}\,c$ for any $c>1$, at the cost of a change in the logarithmic term.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $X_1,\dots,X_n$ ($n\ge1$) i.i.d. with law $P$, and $P_n$ their empirical measure. Let $\mathcal F$ be a countable class of measurable functions $f:S\to\mathbb R$ with $\sup_{f\in\mathcal F}\sup_x|f(x)|<\infty$, and let $R_n(\mathcal F)$ and $G_n(\mathcal F)$ be its Rademacher and Gaussian complexities (expected suprema of $|n^{-1}\sum_i\varepsilon_if(X_i)|$, respectively $|n^{-1}\sum_ig_if(X_i)|$). Let $\varphi:\mathbb R\to\mathbb R$ be nonincreasing, Lipschitz with constant $L(\varphi)$, with $\varphi\ge\mathbf 1_{(-\infty,0]}$, and let $c>1$. Then for every $t>0$:
--
--   1. $$\mathbb P\Big\{\exists f\in\mathcal F:\ P\{f\le0\}>\inf_{\delta\in(0,1]}\Big[P_n\varphi\big(\tfrac f\delta\big)+\frac{4cL(\varphi)}\delta R_n(\mathcal F)+\Big(\frac{\log\log_c(c\,\delta^{-1})}n\Big)^{1/2}\Big]+\frac t{\sqrt n}\Big\}\le2e^{-2t^2};$$
--   2. $$\mathbb P\Big\{\exists f\in\mathcal F:\ P\{f\le0\}>\inf_{\delta\in(0,1]}\Big[P_n\varphi\big(\tfrac f\delta\big)+\frac{\sqrt{2\pi}\,cL(\varphi)}\delta G_n(\mathcal F)+\Big(\frac{\log\log_c(c\,\delta^{-1})}n\Big)^{1/2}\Big]+\frac{t+2}{\sqrt n}\Big\}\le2e^{-2t^2}.$$
--
--   For $c=2$ this is Theorem 2. Letting $c\downarrow1$ brings the constant in front of $R_n(\mathcal F)/\delta$ arbitrarily close to $4$. The price is the logarithmic term $\log\log_c(c/\delta)$, which grows as $c\downarrow1$.
--
--   **Formalization Note** The "minor changes in the logarithmic term" of the paper are made explicit as $\log\log_c(c/\delta)$, written `Real.log (Real.logb c (c / δ))`. The infimum over $\delta\in(0,1]$ is `⨅` over `Set.Ioc 0 1`. The class is a countable indexed family of measurable, uniformly bounded functions. The outer probability is the product measure $P^n$ of the event, with no measurability assumed.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 2, Remark after Theorem 2, p. 8 (arXiv version): constants 8 and 2 sqrt(2 pi) replaced by 4c and sqrt(2 pi) c for any c > 1 'with minor changes in the logarithmic term' (made explicit as log log_c(c/delta)); countable uniformly bounded classes

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem margin_bound_data_dependent_scale_geometric {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B)
    (c : ℝ) (hc : 1 < c) (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφa : Antitone φ)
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
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / δ) + 4 * c * L / δ * Rn +
          Real.sqrt (Real.log (Real.logb c (c / δ)) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) ∧
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ (F j (X i) / δ) +
          Real.sqrt (2 * Real.pi) * c * L / δ * Gn +
          Real.sqrt (Real.log (Real.logb c (c / δ)) / n))) + (t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
