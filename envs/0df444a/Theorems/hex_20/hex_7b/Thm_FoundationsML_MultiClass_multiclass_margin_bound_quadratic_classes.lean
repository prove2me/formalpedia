-- Prove2me | Theorems.hex_20.hex_7b.Thm_FoundationsML_MultiClass_multiclass_margin_bound_quadratic_classes
-- name    : FoundationsML.MultiClass.multiclass_margin_bound_quadratic_classes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:48:00.963771+00:00
-- url     : https://prove2.me/theorems/207b3529-3a87-58ce-97c3-e353a4b154a5
-- title:
--   Multi-class margin bound: $P\{m_f\le0\}\le\inf_\delta[P_n\{m_f\le\delta\}+\frac{8M(2M-1)}{\delta}R_n(\mathcal F)+\sqrt{\log\log_2(2/\delta)/n}]+t/\sqrt n$ (KP Thm 11)
-- statement:
--   This is Theorem 11 of Koltchinskii and Panchenko, their generalization bound for multi-class classification in terms of the empirical margin distribution. The complexity term depends quadratically on the number $M$ of classes.
--
--   Let $\mathcal Y$ be a finite set of $M\ge2$ labels, $(S,\mathcal A)$ a measurable space, and $P$ a probability measure on $\tilde S=S\times\mathcal Y$. Let $(X_1,Y_1),\dots,(X_n,Y_n)$ ($n\ge1$) be i.i.d. with law $P$, and $P_n$ their empirical measure. Let $\tilde{\mathcal F}$ be a countable class of scoring functions $f:S\times\mathcal Y\to\mathbb R$, measurable in $x$ for each label, with $\sup_{f,x,y}|f(x,y)|<\infty$. The margin of $f$ on a labeled example is
--   $$
--   m_f(x,y)=f(x,y)-\max_{y'\ne y}f(x,y'),
--   $$
--   so $f$ misclassifies $(x,y)$ iff $m_f(x,y)\le0$. Let $\mathcal F=\{f(\cdot,y):f\in\tilde{\mathcal F},y\in\mathcal Y\}$ and
--   $$
--   R_n(\mathcal F)=\mathbb E\sup_{f\in\tilde{\mathcal F},\,y\in\mathcal Y}\Big|\frac1n\sum_{i=1}^n\varepsilon_if(X_i,y)\Big| .
--   $$
--   Then for every $t>0$,
--   $$
--   \mathbb P\Big\{\exists f\in\tilde{\mathcal F}:\ P\{m_f\le0\}>\inf_{\delta\in(0,1]}\Big[P_n\{m_f\le\delta\}+\frac{8M(2M-1)}\delta R_n(\mathcal F)+\Big(\frac{\log\log_2(2\delta^{-1})}n\Big)^{1/2}\Big]+\frac t{\sqrt n}\Big\}\le2e^{-2t^2}.
--   $$
--
--   This is the multi-class analogue of the binary margin bound (Theorem 2). It is the result that Mohri, Rostamizadeh and Talwalkar's multi-class margin bound (Theorem 9.2) refines, reducing the dependence on $M$ from quadratic to linear.
--
--   **Formalization Note** Labels are `Fin (l+2)`, so $M=l+2$, and $\max_{y'\ne y}$ ranges over $y'=$ `y.succAbove r`, $r\in$ `Fin (l+1)`. $P_n\{m_f\le\delta\}$ is the average $n^{-1}\sum_i\mathbf 1\{m_f(X_i,Y_i)\le\delta\}$. The infimum over $\delta\in(0,1]$ is `⨅` over `Set.Ioc 0 1`, and $\log_2$ is `Real.logb 2`. The class is a countable indexed family; the paper allows any class with pointwise bounded values. The outer probability is the product measure $P^n$ of the event, with no measurability assumed.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 5, Theorem 11 and its proof via Theorem 2 and Lemma 2, pp. 22-25 (arXiv version); countable uniformly bounded classes of scoring functions

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem multiclass_margin_bound_quadratic_classes {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι] {l : ℕ}
    (P : Measure (S × Fin (l + 2))) [IsProbabilityMeasure P]
    (f : ι → S → Fin (l + 2) → ℝ) (hfm : ∀ j y, Measurable fun x => f j x y)
    (hfb : ∃ B : ℝ, ∀ j x y, |f j x y| ≤ B) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let m : ι → S × Fin (l + 2) → ℝ := fun j z =>
      f j z.1 z.2 - univ.sup' univ_nonempty fun r : Fin (l + 1) => f j z.1 (z.2.succAbove r)
    let RnF : ℝ := ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ jy : ι × Fin (l + 2),
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f jy.1 (Z i).1 jy.2|
        ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Fin (l + 2) | ∃ j, (P {z | m j z ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, (if m j (Z i) ≤ δ then (1 : ℝ) else 0) +
          8 * ((l + 2) * (2 * (l + 2) - 1)) / δ * RnF +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
