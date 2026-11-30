-- Prove2me | Theorems.hex_14.hex_a5.Thm_FoundationsML_ModelSelection_hinge_pointwise_minimizer_unique_sign
-- name    : FoundationsML.ModelSelection.hinge_pointwise_minimizer_unique_sign
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:55:56.044693+00:00
-- url     : https://prove2.me/theorems/14a51379-bb2f-59c3-a7ea-e9a882589255
-- title:
--   Hinge loss: the unique pointwise minimizer is $\operatorname{sgn}(2\eta-1)$
-- statement:
--   The minimizer of the pointwise hinge risk is the Bayes classifier itself, so the hinge loss, unlike the logistic and exponential losses, does not estimate conditional probabilities.
--
--   Let $\Phi(u)=\max(0,1+u)$ be the hinge loss and, for $\eta(x)\in[0,1]$,
--   $$L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$$
--   the pointwise hinge risk of the score $u$.
--
--   1. If $\frac12<\eta(x)<1$, then $u=1$ is the **unique** minimizer: $L_\Phi(x,1)<L_\Phi(x,u)$ for every $u\ne1$.
--   2. If $0<\eta(x)<\frac12$, then $u=-1$ is the unique minimizer: $L_\Phi(x,-1)<L_\Phi(x,u)$ for every $u\ne-1$.
--
--   Thus the hinge-risk minimizer is $h^*_\Phi=\operatorname{sgn}(2\eta-1)$, the Bayes classifier. It is classification-calibrated, as Theorem 4.7 with $s=1$ shows, but the value of $\eta(x)$ cannot be recovered from it. This contrasts with `logistic_excess_risk_ge_probability_estimation_error` and `exp_excess_risk_ge_probability_estimation_error`, where small excess surrogate risk forces an accurate probability estimate. The boundary cases $\eta\in\{0,\frac12,1\}$ are excluded because there the minimizer is not unique.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7 (pp. 76-77), hinge loss Phi(u) = max(0, 1 + u)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Hinge loss in Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, Section 4.7, pp. 76–77): for `η(x) ∈ (1/2, 1)` the score `u = 1` is the unique
minimizer of the pointwise hinge risk, and for `η(x) ∈ (0, 1/2)` the unique minimizer is `u = −1`;
so the hinge minimizer is `sgn(2η − 1)` and carries no further information about `η`. -/
theorem hinge_pointwise_minimizer_unique_sign {X : Type*} (η : X → ℝ) (x : X) :
    (η x ∈ Set.Ioo (1 / 2 : ℝ) 1 → ∀ u, u ≠ 1 →
      PhiLossPointwise η (fun t => max 0 (1 + t)) x 1 <
        PhiLossPointwise η (fun t => max 0 (1 + t)) x u) ∧
    (η x ∈ Set.Ioo (0 : ℝ) (1 / 2) → ∀ u, u ≠ -1 →
      PhiLossPointwise η (fun t => max 0 (1 + t)) x (-1) <
        PhiLossPointwise η (fun t => max 0 (1 + t)) x u) := by sorry

end FoundationsML.ModelSelection
