-- Prove2me | Theorems.hex_01.hex_0f.Thm_FoundationsML_ModelSelection_optimal_surrogate_risks_vs_bayes_error
-- name    : FoundationsML.ModelSelection.optimal_surrogate_risks_vs_bayes_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:37.671921+00:00
-- url     : https://prove2.me/theorems/010feb1a-6da7-51c5-8657-b40554aaef7b
-- title:
--   Optimal surrogate risks vs Bayes error: $2R^*\le\mathcal L^*_{\mathrm{sq}}\le4R^*(1-R^*)$, $\mathcal L^*_{\mathrm{sq}}\le\mathcal L^*_{\exp}$, $2R^*\le\mathcal L^*_{\log}$
-- statement:
--   The optimal surrogate risks of the losses in Section 4.7 compare with the Bayes error as follows.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Let $R^*=R(h^*)$ be the Bayes error, where $h^*=\eta-\frac12$ is the Bayes scoring function. The optimal pointwise risks of the square loss $(1+u)^2$, the exponential loss $e^u$ and the logistic loss $\log_2(1+e^u)$ are $4\eta(1-\eta)$, $2\sqrt{\eta(1-\eta)}$ and $H_2(\eta)=-\eta\log_2\eta-(1-\eta)\log_2(1-\eta)$. Then:
--
--   1. $2R^*\le\mathbb E\big[4\eta(1-\eta)\big]$;
--   2. $\mathbb E\big[4\eta(1-\eta)\big]\le4R^*(1-R^*)$;
--   3. $\mathbb E\big[4\eta(1-\eta)\big]\le\mathbb E\big[2\sqrt{\eta(1-\eta)}\big]$;
--   4. $2R^*\le\mathbb E\big[H_2(\eta)\big]$.
--
--   Since the optimal hinge risk is $2R^*$, items 1, 3 and 4 say that the hinge loss has the smallest optimal risk among these surrogates. Items 1–2 are the Cover–Hart inequalities: $\mathbb E[2\eta(1-\eta)]$, the asymptotic error of the nearest-neighbour rule, lies between $R^*$ and $2R^*(1-R^*)$. In particular, the optimal square-loss risk determines the Bayes error up to a factor $2$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7 (pp. 74-77), loss list p. 77 and Exercises 4.2-4.3; T. Cover, P. Hart, Nearest neighbor pattern classification, IEEE Trans. Inf. Theory 13 (1967)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Optimal surrogate risks of Section 4.7 versus the Bayes error (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.7, pp. 74–77; Cover & Hart 1967):
with `R* = R(h*)`, `2R* ≤ L*_sq ≤ 4R*(1 − R*)`, `L*_sq ≤ L*_exp`, and `2R* ≤ L*_log`, where
`L*_sq = E[4η(1−η)]`, `L*_exp = E[2√(η(1−η))]`, `L*_log = E[H₂(η)]` (bits). -/
theorem optimal_surrogate_risks_vs_bayes_error {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    2 * ScoringRisk DX η (BayesScore η) ≤ ∫ x, 4 * η x * (1 - η x) ∂DX ∧
    ∫ x, 4 * η x * (1 - η x) ∂DX ≤
      4 * ScoringRisk DX η (BayesScore η) * (1 - ScoringRisk DX η (BayesScore η)) ∧
    ∫ x, 4 * η x * (1 - η x) ∂DX ≤ ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX ∧
    2 * ScoringRisk DX η (BayesScore η) ≤
      ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX := by sorry

end FoundationsML.ModelSelection
