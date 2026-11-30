-- Prove2me | Theorems.hex_25.hex_af.Thm_FoundationsML_MultiClass_margin_cost_family_rademacher_bound
-- name    : FoundationsML.MultiClass.margin_cost_family_rademacher_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:22:08.876516+00:00
-- url     : https://prove2.me/theorems/25af4b17-f08e-53c1-90f7-926e5d9dd7d7
-- title:
--   Margin-cost bound over a countable cost family: $P\{f\le0\}\le\inf_k[P_n\varphi_k(f)+4L(\varphi_k)R_n(\mathcal F)+\sqrt{\log k/n}]+t/\sqrt n$ (KP Thm 1)
-- statement:
--   This is the first bound of Theorem 1 of Koltchinskii and Panchenko: a uniform bound on the misclassification probability $P\{f\le0\}$ of every function of a class in terms of an empirical margin cost, the Rademacher complexity of the class, and a penalty for the choice of the cost function from a countable family.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $X_1,\dots,X_n$ ($n\ge1$) i.i.d. with law $P$, and $P_n=n^{-1}\sum_i\delta_{X_i}$ their empirical measure. Let $\mathcal F$ be a countable class of measurable functions $f:S\to\mathbb R$ with $\sup_{f\in\mathcal F}\sup_x|f(x)|<\infty$, and
--   $$
--   R_n(\mathcal F)=\mathbb E\sup_{f\in\mathcal F}\Big|\frac1n\sum_{i=1}^n\varepsilon_if(X_i)\Big|
--   $$
--   its Rademacher complexity, where $\varepsilon_1,\dots,\varepsilon_n$ are i.i.d. signs independent of the sample. Let $\Phi=\{\varphi_k:k\ge1\}$ be a countable family of margin cost functions: each $\varphi_k:\mathbb R\to\mathbb R$ is Lipschitz with constant $L(\varphi_k)$ and satisfies $\mathbf 1_{(-\infty,0]}\le\varphi_k$. Then for every $t>0$,
--   $$
--   \mathbb P\Big\{\exists f\in\mathcal F:\ P\{f\le0\}>\inf_{k\ge1}\Big[P_n\varphi_k(f)+4L(\varphi_k)R_n(\mathcal F)+\Big(\frac{\log k}n\Big)^{1/2}\Big]+\frac t{\sqrt n}\Big\}\ \le\ 2e^{-2t^2}.
--   $$
--
--   The bound lets one choose the margin cost (for instance the scale $\delta$ of a ramp function $\varphi(\cdot/\delta)$) after seeing the data, at the price of the $\sqrt{\log k/n}$ term. It is the basis of the margin bounds of Theorems 2–4 and of the multi-class bound of Theorem 11 in the paper.
--
--   **Formalization Note** The cost functions are indexed by $k\in\mathbb N=\{0,1,\dots\}$ with penalty $\sqrt{\log(k+1)/n}$, which is the paper's family $\{\varphi_k:k\ge1\}$ relabelled. The class is a countable indexed family $(F_j)_{j\in\iota}$ of measurable, uniformly bounded functions; countability makes all suprema measurable, and uniform boundedness makes $R_n(\mathcal F)$ a finite expectation (the paper only assumes that $\{f(x):f\in\mathcal F\}$ is bounded for each $x$). The expectation over signs is the average over the $2^n$ sign vectors, the supremum is `⨆ j`, and the outer probability is the product measure $P^n$ of the event (no measurability of the event is assumed).
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 2, Theorem 1 (first bound) and its proof, pp. 6-7 (arXiv version); stated for countable uniformly bounded classes of measurable functions

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem margin_cost_family_rademacher_bound {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B)
    (φ : ℕ → ℝ → ℝ) (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hlip : ∀ k x y, |φ k x - φ k y| ≤ L k * |x - y|)
    (hind : ∀ k x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ k x)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ k : ℕ, ((1 / (n : ℝ)) * ∑ i, φ k (F j (X i)) + 4 * L k * Rn +
          Real.sqrt (Real.log (k + 1) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
