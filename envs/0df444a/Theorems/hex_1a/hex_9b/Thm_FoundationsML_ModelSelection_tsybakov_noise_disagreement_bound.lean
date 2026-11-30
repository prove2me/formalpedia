-- Prove2me | Theorems.hex_1a.hex_9b.Thm_FoundationsML_ModelSelection_tsybakov_noise_disagreement_bound
-- name    : FoundationsML.ModelSelection.tsybakov_noise_disagreement_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:35:16.441198+00:00
-- url     : https://prove2.me/theorems/1a9b4013-1273-5b87-8619-bbc836182617
-- title:
--   Tsybakov noise: $\mathbb P(\operatorname{sgn}h\ne\operatorname{sgn}h^*)\le(R(h)-R^*)/t+Bt^\kappa$
-- statement:
--   Under Tsybakov's low-noise condition, a classifier with small excess error rarely disagrees with the Bayes classifier.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Write $h^*=\eta-\frac12$ for the Bayes score. Assume **Tsybakov's noise condition** with constants $B$ and $\kappa$:
--   $$\mathbb P_{x\sim D_{\mathcal X}}\big(|2\eta(x)-1|\le t\big)\le B\,t^\kappa\qquad\text{for all }t>0 .$$
--   Let $h$ be a measurable scoring function, and let
--   $$D=\{x: h(x)<0\le h^*(x)\}\cup\{x: h^*(x)<0\le h(x)\}$$
--   be the set where the classifier $\operatorname{sgn}h$ disagrees with the Bayes classifier $\operatorname{sgn}h^*$, with $\operatorname{sgn}0=+1$. Then for every $t>0$,
--   $$D_{\mathcal X}(D)\le\frac{R(h)-R^*}{t}+B\,t^\kappa .$$
--
--   Choosing $t=(R(h)-R^*)^{1/(\kappa+1)}$ gives $D_{\mathcal X}(D)\le(1+B)\,(R(h)-R^*)^{\kappa/(\kappa+1)}$. This is Tsybakov's margin condition in its "variance" form, the key ingredient for fast rates of empirical risk minimization under low noise. It complements the excess-error identity of Lemma 4.5, $R(h)-R^*=\mathbb E[|2\eta-1|\,1_D]$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Lemma 4.5 (p. 75); A. B. Tsybakov, Optimal aggregation of classifiers in statistical learning, Ann. Statist. 32 (2004), Proposition 1

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Tsybakov's noise condition controls the disagreement with the Bayes classifier by the excess
error (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Lemma 4.5,
p. 75; Tsybakov 2004, Proposition 1): if `P(|2η − 1| ≤ t) ≤ B t^κ` for all `t > 0`, then for every
`t > 0`, `P(sgn h ≠ sgn h*) ≤ (R(h) − R*)/t + B t^κ`. -/
theorem tsybakov_noise_disagreement_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (B κ : ℝ) (htsy : ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ B * t ^ κ)
    (h : X → ℝ) (hh_meas : Measurable h) :
    ∀ t > 0, DX.real {x | (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)} ≤
      (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) / t + B * t ^ κ := by sorry

end FoundationsML.ModelSelection
