-- Prove2me | Theorems.hex_28.hex_b3.Thm_ReputationExit_laplacian_belief_derivative
-- name    : ReputationExit.laplacian_belief_derivative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:48:51.79678+00:00
-- url     : https://prove2.me/theorems/28b3990e-9981-5fe6-a020-bb09a77249fd
-- title:
--   Derivative of the Laplacian belief along cutoff strategies
-- statement:
--   The derivative of the **Laplacian belief** along the family of cutoff strategies, the basic quantity behind the uniqueness part of Proposition 5 of Luo, *Reputation in the Shadow of Exit* (p. 20).
--
--   **Setting.** Let $p$ be a positive, bounded, differentiable prior density on $\mathbb R$ with $|p'|\le(S+g)p$ for a constant $S$ and an integrable $g\ge0$. Let $q$ be a $C^1$ noise density with bounded derivative satisfying
--   $$c_1e^{-|e|}\le q(e)\le c_2e^{-|e|}.$$
--   Let $Q(e)=\int_{-\infty}^e q$ be the noise distribution function and $\varsigma>0$ the noise level.
--
--   **Cutoff parametrization.** When all dissidents attack below the cutoff signal $y$, the attack mass at state $\theta$ is $Q((y-\theta)/\varsigma)$. The regime falls exactly below the threshold $\theta_h(y)$ solving $\theta=Q((y-\theta)/\varsigma)$. It is convenient to parametrize cutoffs by the noise quantile $e=(y-\theta_h)/\varsigma$:
--   $$\theta_h=Q(e),\qquad y(e)=Q(e)+\varsigma e,$$
--   and $e\mapsto y(e)$ is a strictly increasing bijection. Write
--   $$N(e)=\int_{t\le Q(e)}p(t)\,q\Big(\frac{y(e)-t}{\varsigma}\Big)dt,\qquad Z(e)=\int_{\mathbb R}p(t)\,q\Big(\frac{y(e)-t}{\varsigma}\Big)dt,$$
--   so that $H(e)=N(e)/Z(e)$ is the posterior probability that the regime falls, held by the marginal dissident at the cutoff. The cutoff gain at cost $c$ is $(1+c)H(e)-c$.
--
--   **Statement.** For every $e_0$, the function $H$ is differentiable at $e_0$ with
--   $$H'(e_0)=\frac{-\varsigma\,p(Q(e_0))\,q(e_0)\,Z+\big(q(e_0)+\varsigma\big)\big(AZ-N(A+B)\big)}{Z^2},$$
--   where $N=N(e_0)$, $Z=Z(e_0)$ and
--   $$A=\int_{t\le Q(e_0)}p'(t)\,q\Big(\frac{y(e_0)-t}{\varsigma}\Big)dt,\qquad B=\int_{t>Q(e_0)}p'(t)\,q\Big(\frac{y(e_0)-t}{\varsigma}\Big)dt.$$
--
--   The first term is the flat-prior part. It is strictly negative and of the size of the posterior density at the threshold. The second term involves only the slope of the prior, and $AZ-N(A+B)=AU-NB$ with $U=Z-N$ is a covariance between the prior score $p'/p$ and the event $\{\theta\le\theta_h\}$ under the posterior. Equilibrium uniqueness, i.e. single crossing of the cutoff gain, follows wherever the covariance term is dominated by the flat term. That is the quantitative content of Proposition 5's "standard arguments from the global games literature".
--
--   **Formalization Note.** The noise derivative appears only through differentiability; integration by parts transfers every derivative onto the prior.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Proposition 5, p. 20 (uniqueness of the cutoff equilibrium; proof in the appendix via Frankel, Morris and Pauzner 2003)

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Proposition 5, p. 20 (appendix proof via Frankel--Morris--Pauzner): the derivative of the Laplacian belief F_θ(θ_h(y)|y) along the parametrization of cutoffs by the noise quantile e. -/
theorem laplacian_belief_derivative (p p' g q q' : ℝ → ℝ) (Q' ς c1 c2 S P : ℝ)
    (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
    (hpP : ∀ t, p t ≤ P) (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
    (hc1 : 0 < c1) (hlo : ∀ e, c1 * Real.exp (-|e|) ≤ q e)
    (hhi : ∀ e, q e ≤ c2 * Real.exp (-|e|)) (hqi : Integrable q) (e0 : ℝ) :
    let Q : ℝ → ℝ := fun e => ∫ u in Iic e, q u
    let y : ℝ → ℝ := fun e => Q e + ς * e
    let N : ℝ → ℝ := fun e => ∫ t in Iic (Q e), p t * q ((y e - t) / ς)
    let Z : ℝ → ℝ := fun e => ∫ t, p t * q ((y e - t) / ς)
    let A : ℝ := ∫ t in Iic (Q e0), p' t * q ((y e0 - t) / ς)
    let B : ℝ := ∫ t in Ioi (Q e0), p' t * q ((y e0 - t) / ς)
    HasDerivAt (fun e => N e / Z e)
      ((-(ς * p (Q e0) * q e0) * Z e0 + (q e0 + ς) * (A * Z e0 - N e0 * (A + B))) / Z e0 ^ 2) e0 := by sorry

end ReputationExit
