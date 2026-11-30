-- Prove2me | Theorems.hex_21.hex_02.Thm_FoundationsML_ModelSelection_logistic_excess_risk_ge_probability_estimation_error
-- name    : FoundationsML.ModelSelection.logistic_excess_risk_ge_probability_estimation_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:24:29.026238+00:00
-- url     : https://prove2.me/theorems/21027eb0-fd95-5fa5-8543-42d2bcb4a429
-- title:
--   Logistic loss: $\frac{2}{\ln2}\mathbb E[(\eta-\sigma(h))^2]\le\mathcal L_\Phi(h)-\mathcal L^*_\Phi$
-- statement:
--   The excess logistic risk controls how well the logistic model estimates the conditional probability $\eta$.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Let $\Phi(u)=\log_2(1+e^u)$ be the logistic loss. Let $h$ be a measurable scoring function with integrable logistic loss, and let
--   $$\sigma(h(x))=\frac{1}{1+e^{-h(x)}}$$
--   be the probability of the positive class that $h$ induces. Write $H_2(\eta)=-\eta\log_2\eta-(1-\eta)\log_2(1-\eta)$, so that $\mathcal L^*_\Phi=\mathbb E[H_2(\eta)]$. Then
--   $$\frac{2}{\ln2}\,\mathbb E_x\Big[\big(\eta(x)-\sigma(h(x))\big)^2\Big]\ \le\ \mathcal L_\Phi(h)-\mathbb E_x\big[H_2(\eta(x))\big].$$
--
--   A small excess logistic risk thus forces $\sigma(h)$ to be an accurate $L^2$ estimate of $\eta$, not merely to have the right sign. Combined with the plug-in bound `excess_error_le_l1_distance_to_regression_function`, this gives another route to the logistic case of Theorem 4.7. The proof writes the excess risk as an expected Bernoulli Kullback–Leibler divergence (`logistic_loss_excess_risk_kl_identity`) and applies Pinsker's inequality.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and logistic loss with s = 2 (p. 77); Pinsker's inequality for Bernoulli distributions

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Logistic loss in Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Theorem 4.7, pp. 76–77): the excess logistic risk of `h` dominates the
mean squared error of the induced probability estimate `σ(h) = 1/(1 + e^{−h})`:
`(2/ln 2) E[(η − σ(h))²] ≤ L_Φ(h) − E[H₂(η)]`. -/
theorem logistic_excess_risk_ge_probability_estimation_error {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    2 / Real.log 2 * ∫ x, (η x - 1 / (1 + Real.exp (-h x))) ^ 2 ∂DX ≤
      ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX := by sorry

end FoundationsML.ModelSelection
