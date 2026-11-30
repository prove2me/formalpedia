-- Prove2me | Theorems.hex_16.hex_62.Thm_FoundationsML_ModelSelection_massart_noise_implies_tsybakov_all_exponents
-- name    : FoundationsML.ModelSelection.massart_noise_implies_tsybakov_all_exponents
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:12.624147+00:00
-- url     : https://prove2.me/theorems/16628e08-2f4f-5558-aab6-f4e29d6d375c
-- title:
--   Massart noise $|2\eta-1|\ge\gamma$ implies Tsybakov noise $\mathbb P(|2\eta-1|\le t)\le\gamma^{-\kappa}t^\kappa$ for every $\kappa$
-- statement:
--   Massart's noise condition is the limit $\kappa\to\infty$ of Tsybakov's noise condition: it implies Tsybakov's condition with every exponent.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to\mathbb R$. Suppose that **Massart's condition** holds: for some $\gamma>0$,
--   $$|2\eta(x)-1|\ge\gamma\qquad\text{for all }x .$$
--   Then for every $\kappa\ge0$, **Tsybakov's condition** holds with exponent $\kappa$ and constant $B=\gamma^{-\kappa}$:
--   $$\mathbb P_{x\sim D_{\mathcal X}}\big(|2\eta(x)-1|\le t\big)\le\gamma^{-\kappa}\,t^\kappa\qquad\text{for all }t>0 .$$
--
--   This lets every Tsybakov-noise result be applied under Massart noise with an arbitrarily large exponent. Examples are `convex_surrogate_bound_tsybakov_noise_rate` and `tsybakov_noise_disagreement_rate`. As $\kappa\to\infty$ their rates $\Delta^{(\kappa+1)/(\kappa+s)}$ and $(R(h)-R^*)^{\kappa/(\kappa+1)}$ approach the linear rates of the Massart results.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76), low-noise refinements; A. B. Tsybakov, Optimal aggregation of classifiers in statistical learning, Ann. Statist. 32 (2004); P. Massart, E. Nedelec, Risk bounds for statistical learning, Ann. Statist. 34 (2006)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Massart's noise condition implies Tsybakov's condition for every exponent (low-noise refinements
of Theorem 4.7 in Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
p. 76; Tsybakov 2004): if `|2η − 1| ≥ γ > 0` everywhere, then for every `κ ≥ 0` and `t > 0`,
`P(|2η − 1| ≤ t) ≤ γ^{−κ} t^κ`. -/
theorem massart_noise_implies_tsybakov_all_exponents {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hmassart : ∀ x, γ ≤ |2 * η x - 1|) :
    ∀ κ : ℝ, 0 ≤ κ → ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ γ ^ (-κ) * t ^ κ := by sorry

end FoundationsML.ModelSelection
