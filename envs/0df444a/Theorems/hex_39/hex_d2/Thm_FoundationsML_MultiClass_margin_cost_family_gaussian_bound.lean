-- Prove2me | Theorems.hex_39.hex_d2.Thm_FoundationsML_MultiClass_margin_cost_family_gaussian_bound
-- name    : FoundationsML.MultiClass.margin_cost_family_gaussian_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:11.800463+00:00
-- url     : https://prove2.me/theorems/39d2f78d-e19f-50df-a217-96b6db0238a5
-- title:
--   Margin-cost bound with Gaussian complexity: $P\{f\le0\}\le\inf_k[P_n\varphi_k(f)+\sqrt{2\pi}L(\varphi_k)G_n(\mathcal F)+\sqrt{\log k/n}]+(t+2)/\sqrt n$ (KP Thm 1)
-- statement:
--   This is the second bound of Theorem 1 of Koltchinskii and Panchenko, the Gaussian-complexity version of their margin-cost bound: a uniform bound on the misclassification probability $P\{f\le0\}$ of every function of a class in terms of an empirical margin cost, the Gaussian complexity of the class, and a penalty for the choice of the cost function from a countable family.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $X_1,\dots,X_n$ ($n\ge1$) i.i.d. with law $P$, and $P_n=n^{-1}\sum_i\delta_{X_i}$ their empirical measure. Let $\mathcal F$ be a countable class of measurable functions $f:S\to\mathbb R$ with $\sup_{f\in\mathcal F}\sup_x|f(x)|<\infty$, and
--   $$
--   G_n(\mathcal F)=\mathbb E\sup_{f\in\mathcal F}\Big|\frac1n\sum_{i=1}^ng_if(X_i)\Big|
--   $$
--   its Gaussian complexity, where $g_1,\dots,g_n$ are i.i.d. standard Gaussian variables independent of the sample. Let $\Phi=\{\varphi_k:k\ge1\}$ be a countable family of margin cost functions: each $\varphi_k:\mathbb R\to\mathbb R$ is Lipschitz with constant $L(\varphi_k)$ and satisfies $\mathbf 1_{(-\infty,0]}\le\varphi_k$. Then for every $t>0$,
--   $$
--   \mathbb P\Big\{\exists f\in\mathcal F:\ P\{f\le0\}>\inf_{k\ge1}\Big[P_n\varphi_k(f)+\sqrt{2\pi}\,L(\varphi_k)G_n(\mathcal F)+\Big(\frac{\log k}n\Big)^{1/2}\Big]+\frac{t+2}{\sqrt n}\Big\}\ \le\ 2e^{-2t^2}.
--   $$
--
--   Gaussian complexities are often easier to bound than Rademacher complexities, through Slepian-type comparison inequalities. This is how the paper bounds the complexity of neural networks in Section 6.
--
--   **Formalization Note** The cost functions are indexed by $k\in\mathbb N=\{0,1,\dots\}$ with penalty $\sqrt{\log(k+1)/n}$, which is the paper's family $\{\varphi_k:k\ge1\}$ relabelled. The class is a countable indexed family $(F_j)_{j\in\iota}$ of measurable, uniformly bounded functions; the paper only assumes that $\{f(x):f\in\mathcal F\}$ is bounded for each $x$. $G_n(\mathcal F)$ is the iterated integral, first against $\prod_{i<n}\mathcal N(0,1)$ and then against $P^n$, of $\sup_j|n^{-1}\sum_ig_iF_j(X_i)|$ (written `⨆ j`). The outer probability is the product measure $P^n$ of the event; no measurability of the event is assumed.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 2, Theorem 1 (second bound) and its proof including inequality (2.6), pp. 6-7 (arXiv version); stated for countable uniformly bounded classes of measurable functions

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem margin_cost_family_gaussian_bound {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B)
    (φ : ℕ → ℝ → ℝ) (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hlip : ∀ k x y, |φ k x - φ k y| ≤ L k * |x - y|)
    (hind : ∀ k x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ k x)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Gn : ℝ := ∫ X, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, φ k (F j (X i)) +
          Real.sqrt (2 * Real.pi) * L k * Gn + Real.sqrt (Real.log (k + 1) / n))) +
          (t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
