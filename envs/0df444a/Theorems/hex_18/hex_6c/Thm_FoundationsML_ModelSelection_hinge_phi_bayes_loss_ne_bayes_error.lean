-- Prove2me | Theorems.hex_18.hex_6c.Thm_FoundationsML_ModelSelection_hinge_phi_bayes_loss_ne_bayes_error
-- name    : FoundationsML.ModelSelection.hinge_phi_bayes_loss_ne_bayes_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:59:45.496471+00:00
-- url     : https://prove2.me/theorems/186cb171-4689-5c28-8dab-13a579501923
-- title:
--   Hinge loss: $L^*_\Phi=\tfrac12\ne\tfrac14=R^*$ (the claim $L^*_\Phi=R^*$ in Prop. 4.6 fails)
-- statement:
--   For the hinge loss, the minimal $\Phi$-loss differs from the Bayes error (Proposition 4.6).
--
--   Proposition 4.6 states that, for $\Phi$ convex, non-decreasing and differentiable at $0$ with $\Phi'(0)>0$, the minimizer $h^*_\Phi$ of the pointwise loss $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ defines the Bayes classifier, "which implies $L^*_\Phi=R^*$". The sign statement is correct, but the equality $L^*_\Phi=R^*$ fails in general.
--
--   Take the hinge loss $\Phi(u)=\max(0,1+u)$, which satisfies the hypotheses ($\Phi'(0)=1$), a one-point space $X=\{x_0\}$ with $D_X=\delta_{x_0}$, and $\eta\equiv\frac14$. Then:
--
--   1. $u=-1$ minimizes $L_\Phi(x_0,\cdot)$, so $h^*_\Phi\equiv-1$ is a $\Phi$-Bayes solution;
--   2. $$L^*_\Phi=\mathbb E_{x\sim D_X}\big[L_\Phi(x,h^*_\Phi(x))\big]=\tfrac12;$$
--   3. $$R^*=R(h^*)=\tfrac14,\qquad h^*=\eta-\tfrac12;$$
--   4. $R(h^*_\Phi)=\frac14=R^*$.
--
--   Thus $L^*_\Phi=\frac12\ne\frac14=R^*$. What Proposition 4.6 does imply is $R(h^*_\Phi)=R^*$: the $\Phi$-Bayes solution is a Bayes classifier.
--
--   **Formalization Note.** The errors are the platform definitions `ScoringRisk` (error of a scoring function in terms of $\eta$) and `PhiLossPointwise` ($L_\Phi(x,u)$); the one-point space is `Unit` with the Dirac measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Proposition 4.6, p. 75 ('... which implies L*_Phi = R*'); hinge loss listed on p. 77

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The claim "`L*_Φ = R*`" at the end of Proposition 4.6 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 75) fails for the hinge loss
`Φ(u) = max(0, 1 + u)`: on a one-point space with `η ≡ 1/4`, `u = −1` minimizes `L_Φ(x,·)`, so
`L*_Φ = 1/2`, while `R* = R(h*) = 1/4`. The Φ-Bayes solution `h*_Φ ≡ −1` still has error
`R(h*_Φ) = R* = 1/4`. -/
theorem hinge_phi_bayes_loss_ne_bayes_error :
    let Φ : ℝ → ℝ := fun u => max 0 (1 + u)
    let η : Unit → ℝ := fun _ => 1 / 4
    (∀ v : ℝ, PhiLossPointwise η Φ () (-1) ≤ PhiLossPointwise η Φ () v) ∧
      ∫ x, PhiLossPointwise η Φ x (-1) ∂(Measure.dirac ()) = 1 / 2 ∧
      ScoringRisk (Measure.dirac ()) η (BayesScore η) = 1 / 4 ∧
      ScoringRisk (Measure.dirac ()) η (fun _ => -1) = 1 / 4 := by sorry

end FoundationsML.ModelSelection
