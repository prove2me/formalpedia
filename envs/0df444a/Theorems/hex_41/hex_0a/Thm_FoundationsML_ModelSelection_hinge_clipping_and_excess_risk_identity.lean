-- Prove2me | Theorems.hex_41.hex_0a.Thm_FoundationsML_ModelSelection_hinge_clipping_and_excess_risk_identity
-- name    : FoundationsML.ModelSelection.hinge_clipping_and_excess_risk_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:32:34.209215+00:00
-- url     : https://prove2.me/theorems/410afe04-d472-5ca1-9a2d-f2aa593f5f6e
-- title:
--   Hinge loss: clipping to $[-1,1]$ helps, and $\mathcal L_\Phi(h)-\mathcal L^*_\Phi=\mathbb E[|2\eta-1|\,|h-\sigma|]$
-- statement:
--   Two facts about the hinge loss $\Phi(u)=\max(0,1+u)$, the case $s=1$, $c=\frac12$ of Theorem 4.7.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Write
--   $$L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$$
--   for the pointwise hinge risk of the score $u$. Recall that its minimum is $2\min(\eta(x),1-\eta(x))$, so $\mathcal L^*_\Phi=\mathbb E[2\min(\eta,1-\eta)]$.
--
--   1. **Clipping.** For every $x$ and every $u\in\mathbb R$,
--   $$L_\Phi\big(x,\max(-1,\min(1,u))\big)\le L_\Phi(x,u).$$
--   2. **Exact excess risk.** For every measurable $h$ with $|h(x)|\le1$ for all $x$,
--   $$\mathcal L_\Phi(h)-\mathbb E\big[2\min(\eta,1-\eta)\big]=\mathbb E_{x}\Big[\,|2\eta(x)-1|\cdot\big|h(x)-\sigma(x)\big|\,\Big],$$
--   where $\sigma(x)=+1$ if $\eta(x)\ge\frac12$ and $\sigma(x)=-1$ otherwise. Here $\sigma$ is the Bayes classifier.
--
--   By part 1, minimizing the hinge risk can be restricted to scores in $[-1,1]$. On that range, part 2 shows that the excess hinge risk is a margin-weighted $L^1$ distance to the Bayes classifier. Since $|h(x)-\sigma(x)|\ge1$ whenever $h(x)$ and $\sigma(x)$ disagree in sign, part 2 contains the hinge case of Theorem 4.7, $R(h)-R^*\le\mathcal L_\Phi(h)-\mathcal L^*_\Phi$. It is the identity that makes the constant $2c=1$ sharp.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and hinge loss with s = 1, c = 1/2 (p. 77); cf. T. Zhang, Statistical behavior and consistency of classification methods based on convex risk minimization, Ann. Statist. 32 (2004), Section 3

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Hinge loss in Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, Section 4.7, pp. 76–77; cf. Zhang 2004): (1) clipping a score to `[-1, 1]` never
increases the pointwise hinge loss `L_Φ(x, u)`; (2) for scores with `|h| ≤ 1` the excess hinge risk
is exactly `E[|2η − 1| · |h − sgn(2η − 1)|]`. -/
theorem hinge_clipping_and_excess_risk_identity {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ x u, PhiLossPointwise η (fun t => max 0 (1 + t)) x (max (-1) (min 1 u)) ≤
      PhiLossPointwise η (fun t => max 0 (1 + t)) x u) ∧
    ∀ h : X → ℝ, Measurable h → (∀ x, |h x| ≤ 1) →
      ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) h - ∫ x, 2 * min (η x) (1 - η x) ∂DX =
        ∫ x, |2 * η x - 1| * |h x - (if 1 / 2 ≤ η x then 1 else -1)| ∂DX := by sorry

end FoundationsML.ModelSelection
