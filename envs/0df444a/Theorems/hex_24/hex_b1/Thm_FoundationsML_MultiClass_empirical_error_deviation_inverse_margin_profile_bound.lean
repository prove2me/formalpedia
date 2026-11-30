-- Prove2me | Theorems.hex_24.hex_b1.Thm_FoundationsML_MultiClass_empirical_error_deviation_inverse_margin_profile_bound
-- name    : FoundationsML.MultiClass.empirical_error_deviation_inverse_margin_profile_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:44:06.554905+00:00
-- url     : https://prove2.me/theorems/24b1c5a6-66dd-5cfa-a814-69385436487d
-- title:
--   Plug-in deviation bound $|P_n\{f\le0\}-P\{f\le0\}|\le 9R_n(\mathcal F)/\delta+\sqrt{\log\log_2(2/\delta)/n}+t/\sqrt n$, $\delta=H_f^{-1}(R_n)\wedge1$ (KP after Thm 4)
-- statement:
--   This is the explicit deviation bound that Koltchinskii and Panchenko derive from Theorem 4 by plugging in a specific scale $\delta$: the inverse of the margin-band profile at the level of the Rademacher complexity.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $X_1,\dots,X_n$ ($n\ge1$) i.i.d. with law $P$, and $P_n$ their empirical measure. Let $\mathcal F$ be a countable class of measurable functions $f:S\to\mathbb R$ with $\sup_{f\in\mathcal F}\sup_x|f(x)|<\infty$, and suppose its Rademacher complexity $R_n=R_n(\mathcal F)=\mathbb E\sup_{f\in\mathcal F}|n^{-1}\sum_i\varepsilon_if(X_i)|$ is positive. For $f\in\mathcal F$ let
--   $$
--   H_f(\delta)=\delta\,P\{|f|\le\delta\},\qquad H_{n,f}(\delta)=\delta\,P_n\{|f|\le\delta\},
--   $$
--   and define the scales
--   $$
--   \delta_f=\sup\{\delta\in(0,1]:H_f(\delta)\le R_n\},\qquad \hat\delta_f=\sup\{\delta\in(0,1]:H_{n,f}(\delta)\le R_n\}.
--   $$
--   These are the paper's $H_f^{-1}(R_n)\wedge1$ and $H_{n,f}^{-1}(R_n)\wedge1$. Then for every $t>0$, each of the following holds with probability at least $1-4e^{-2t^2}$:
--
--   1. for all $f\in\mathcal F$, $\displaystyle|P_n\{f\le0\}-P\{f\le0\}|\le\frac{9R_n}{\delta_f}+\Big(\frac{\log\log_2(2\delta_f^{-1})}n\Big)^{1/2}+\frac t{\sqrt n}$;
--   2. for all $f\in\mathcal F$, $\displaystyle|P_n\{f\le0\}-P\{f\le0\}|\le\frac{9R_n}{\hat\delta_f}+\Big(\frac{\log\log_2(2\hat\delta_f^{-1})}n\Big)^{1/2}+\frac t{\sqrt n}$.
--
--   The second bound is computable from the data, given $R_n$. Both bounds are small when $f$ puts little mass near its decision boundary.
--
--   **Formalization Note** The scales are written as `sSup` of the sets $\{\delta\in(0,1]:\delta\,p(\delta)\le R_n\}$; these sets are nonempty and bounded, so the supremum is a genuine supremum in $(0,1]$. The positivity of $R_n$ is a hypothesis. The probabilities are stated for the complementary events, through the outer product measure $P^n$, with no measurability assumed. The class is a countable family of measurable, uniformly bounded functions.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 2, p. 9 (arXiv version): the two bounds after Theorem 4 with delta := H_f^{-1}(R_n(F)) min 1 and delta := H_{n,f}^{-1}(R_n(F)) min 1; countable uniformly bounded classes

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem empirical_error_deviation_inverse_margin_profile_bound {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    0 < Rn →
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j,
        |(1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) - (P {x | F j x ≤ 0}).toReal| >
        9 * Rn / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * (P {x | |F j x| ≤ δ}).toReal ≤ Rn} +
          Real.sqrt (Real.log (Real.logb 2
            (2 / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 | δ * (P {x | |F j x| ≤ δ}).toReal ≤ Rn})) / n) +
          t / Real.sqrt n} ≤
      ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) ∧
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j,
        |(1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) - (P {x | F j x ≤ 0}).toReal| >
        9 * Rn / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 |
            δ * ((1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0)) ≤ Rn} +
          Real.sqrt (Real.log (Real.logb 2
            (2 / sSup {δ ∈ Set.Ioc (0 : ℝ) 1 |
              δ * ((1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0)) ≤ Rn})) / n) +
          t / Real.sqrt n} ≤
      ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
