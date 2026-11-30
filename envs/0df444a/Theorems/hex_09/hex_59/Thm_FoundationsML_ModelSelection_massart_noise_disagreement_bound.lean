-- Prove2me | Theorems.hex_09.hex_59.Thm_FoundationsML_ModelSelection_massart_noise_disagreement_bound
-- name    : FoundationsML.ModelSelection.massart_noise_disagreement_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:05:46.599224+00:00
-- url     : https://prove2.me/theorems/09599f0b-d07e-5ff2-81e0-be2d51b4f823
-- title:
--   Massart noise: $\mathbb P(\operatorname{sgn}h\ne\operatorname{sgn}h^*)\le(R(h)-R^*)/\gamma$
-- statement:
--   Under Massart's noise condition, the probability of disagreeing with the Bayes classifier is at most a constant multiple of the excess error.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability, with Bayes score $h^*=\eta-\frac12$. Assume **Massart's noise condition**: for some $\gamma>0$,
--   $$|2\eta(x)-1|\ge\gamma\qquad\text{for all }x .$$
--   Then for every measurable scoring function $h$,
--   $$D_{\mathcal X}\big(\operatorname{sgn}h\ne\operatorname{sgn}h^*\big)\le\frac{R(h)-R^*}{\gamma},$$
--   where the disagreement set is $\{h<0\le h^*\}\cup\{h^*<0\le h\}$ (with $\operatorname{sgn}0=+1$).
--
--   This is the limiting case $\kappa=\infty$ of the Tsybakov bound `tsybakov_noise_disagreement_rate`. It shows that the variance of the excess $0$-$1$ loss is at most $(R(h)-R^*)/\gamma$, the property behind the fast rate $O\big(\frac{\log|H|}{\gamma m}\big)$ of empirical risk minimization under Massart noise.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Lemma 4.5 (p. 75); P. Massart, E. Nedelec, Risk bounds for statistical learning, Ann. Statist. 34 (2006), Section 2

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Massart's noise condition makes the disagreement with the Bayes classifier linear in the
excess error (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Lemma 4.5, p. 75; Massart & Nédélec 2006): if `|2η − 1| ≥ γ > 0` everywhere, then
`P(sgn h ≠ sgn h*) ≤ (R(h) − R*)/γ`. -/
theorem massart_noise_disagreement_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (γ : ℝ) (hγ : 0 < γ) (hmassart : ∀ x, γ ≤ |2 * η x - 1|)
    (h : X → ℝ) (hh_meas : Measurable h) :
    DX.real {x | (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)} ≤
      (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) / γ := by sorry

end FoundationsML.ModelSelection
