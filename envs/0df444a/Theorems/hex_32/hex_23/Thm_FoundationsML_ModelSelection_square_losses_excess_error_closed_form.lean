-- Prove2me | Theorems.hex_32.hex_23.Thm_FoundationsML_ModelSelection_square_losses_excess_error_closed_form
-- name    : FoundationsML.ModelSelection.square_losses_excess_error_closed_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:22:47.845411+00:00
-- url     : https://prove2.me/theorems/3223ac12-be5d-5096-9581-f42b79ca3d36
-- title:
--   Square / squared hinge: $R(h)-R^*\le(\mathcal L_\Phi(h)-\mathbb E[4\eta(1-\eta)])^{1/2}$
-- statement:
--   Excess-error bounds for the square and squared hinge losses, with the optimal loss in closed form (Exercises 4.2–4.3).
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and let $\eta:\mathcal X\to[0,1]$ be measurable, with $\eta(x)=\mathbb P[y=+1\mid x]$. Let $h:\mathcal X\to\mathbb R$ be measurable. Then:
--
--   1. for the square loss $\Phi(u)=(1+u)^2$, if the $\Phi$-loss of $h$ is integrable, $$R(h)-R^*\ \le\ \Big(\mathcal L_\Phi(h)-\mathbb E_{x\sim D_{\mathcal X}}\big[4\eta(x)(1-\eta(x))\big]\Big)^{1/2};$$
--   2. for the squared hinge loss $\Phi(u)=\max(0,1+u)^2$, the same bound holds whenever the $\Phi$-loss of $h$ is integrable.
--
--   Exercises 4.2 and 4.3 ask to show $R(h)-R^*\le[\mathcal L_\Phi(h)-\mathcal L^*_\Phi]^{1/2}$ for these losses. Here the optimal $\Phi$-loss is explicit. For both losses the $\Phi$-Bayes solution is $h^*_\Phi(x)=2\eta(x)-1$, which is measurable, and $\mathcal L^*_\Phi=\mathbb E[4\eta(1-\eta)]$ (see `square_and_squared_hinge_phi_loss_pointwise_min`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Exercises 4.2-4.3 (p. 78) with Theorem 4.7

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Exercises 4.2–4.3 with the optimal Φ-loss in closed form (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 78): for measurable `η` with values in
`[0,1]` and measurable `h` with integrable loss, for the square loss `(1 + u)^2` and for the
squared hinge loss `max(0, 1 + u)^2`, `R(h) − R* ≤ (L_Φ(h) − E[4η(1 − η)])^{1/2}`, since in both
cases `L*_Φ = E[4η(1 − η)]`. -/
theorem square_losses_excess_error_closed_form {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (h : X → ℝ) (hh_meas : Measurable h) :
    (Integrable (fun x => PhiLossPointwise η (fun t => (1 + t) ^ 2) x (h x)) DX →
      ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
        (ExpectedPhiLoss DX η (fun t => (1 + t) ^ 2) h -
          ∫ x, 4 * η x * (1 - η x) ∂DX) ^ (1 / 2 : ℝ)) ∧
    (Integrable (fun x => PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x (h x)) DX →
      ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
        (ExpectedPhiLoss DX η (fun t => (max 0 (1 + t)) ^ 2) h -
          ∫ x, 4 * η x * (1 - η x) ∂DX) ^ (1 / 2 : ℝ)) := by sorry

end FoundationsML.ModelSelection
