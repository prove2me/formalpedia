-- Prove2me | Theorems.hex_17.hex_76.Thm_ReputationExit_laplacian_belief_strictly_decreasing
-- name    : ReputationExit.laplacian_belief_strictly_decreasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:58:04.896618+00:00
-- url     : https://prove2.me/theorems/17767cde-7b58-5a6b-9440-5e2280b1e614
-- title:
--   The Laplacian belief is strictly decreasing (quantitative Proposition 5)
-- statement:
--   A quantitative form of the uniqueness argument behind Proposition 5 of Luo, *Reputation in the Shadow of Exit* (p. 20). It does not need log-concave noise or a globally regular prior.
--
--   **Noise.** $q$ is a $C^1$ density with bounded derivative and
--   $$c_1e^{-|e|}\le q(e)\le c_2e^{-|e|}\qquad(e\in\mathbb R).$$
--   $Q$ denotes its distribution function.
--
--   **Prior.** $p$ is a positive, bounded, integrable, differentiable density whose score splits as
--   $$\frac{p'}{p}=s_1+s_2,$$
--   where:
--   1. $s_1$ is bounded by $S$ and $L_2$-Lipschitz (the regular part);
--   2. $s_2$ is integrable with $\int|s_2|\le\Omega$ (a part of small total mass, e.g. fine wiggles of $\log p$).
--
--   **Cutoff parametrization.** As in [the derivative of the Laplacian belief](p2m:theorem/28b3990e-9981-5fe6-a020-bb09a77249fd), parametrize cutoff strategies by the noise quantile $e$: the cutoff signal is $y(e)=Q(e)+\varsigma e$, the threshold state is $Q(e)$, and
--   $$H(e)=\frac{\int_{t\le Q(e)}p(t)\,q\big((y(e)-t)/\varsigma\big)\,dt}{\int_{\mathbb R}p(t)\,q\big((y(e)-t)/\varsigma\big)\,dt}$$
--   is the marginal dissident's posterior probability that the regime falls.
--
--   **Statement.** Let $\varsigma>0$ and $E_0$ satisfy $S\varsigma\le\frac14$ and
--   $$(c_2+\varsigma)\,c_2\,e^{\Omega+2E_0}\Big(15L_2\varsigma+\frac{\Omega}{\varsigma}\Big)<c_1.$$
--   Then $H$ is strictly decreasing on $[-E_0,E_0]$.
--
--   Since the cutoff gain at cost $c$ is $(1+c)H-c$, every level $c/(1+c)$ is crossed at most once by $H$ on $[-E_0,E_0]$. Combined with crude dominance bounds outside this window, this gives single crossing, hence uniqueness of the equilibrium, simultaneously for a whole band of costs. The condition is explicit: it asks that the noise level be small compared with the inverse Lipschitz constant of the regular score, and large compared with the total mass of the irregular part. This makes it usable for priors that are irregular only at scales far from $\varsigma$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Proposition 5, p. 20 (uniqueness of the cutoff equilibrium; standard global-games argument of Frankel, Morris and Pauzner 2003)

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Proposition 5, p. 20 (uniqueness part, made quantitative): the Laplacian belief is strictly decreasing along cutoffs whose noise quantile lies in [-E0, E0], for priors whose score is Lipschitz up to a part of small total mass. -/
theorem laplacian_belief_strictly_decreasing (p p' s1 s2 q q' : ℝ → ℝ) (Q' ς c1 c2 S P L2 Ω E0 : ℝ)
    (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
    (hpP : ∀ t, p t ≤ P) (hp' : ∀ t, p' t = p t * (s1 t + s2 t))
    (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
    (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
    (hc1 : 0 < c1) (hlo : ∀ e, c1 * Real.exp (-|e|) ≤ q e)
    (hhi : ∀ e, q e ≤ c2 * Real.exp (-|e|)) (hqi : Integrable q) (hSς : S * ς ≤ 1 / 4)
    (hcond : (c2 + ς) * c2 * Real.exp (Ω + 2 * E0) * (15 * L2 * ς + Ω / ς) < c1) :
    let Q : ℝ → ℝ := fun e => ∫ u in Iic e, q u
    let y : ℝ → ℝ := fun e => Q e + ς * e
    StrictAntiOn (fun e => (∫ t in Iic (Q e), p t * q ((y e - t) / ς)) /
      ∫ t, p t * q ((y e - t) / ς)) (Icc (-E0) E0) := by sorry

end ReputationExit
