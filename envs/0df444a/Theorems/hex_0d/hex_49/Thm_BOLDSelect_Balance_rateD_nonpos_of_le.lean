-- Prove2me | Theorems.hex_0d.hex_49.Thm_BOLDSelect_Balance_rateD_nonpos_of_le
-- name    : BOLDSelect.Balance.rateD_nonpos_of_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:35:21.977267+00:00
-- url     : https://prove2.me/theorems/0d497d6b-f7ad-5aa5-8e05-1dada45374a1
-- title:
--   $D_x(u;\theta)\le0$ for $u\le\theta$
-- statement:
--   Let $F_x(\theta)$ be a probability law with finite mean $\theta$, with rate function $I_x(\cdot;\theta)$ and derivative $D_x(u;\theta)=\partial I_x(u;\theta)/\partial u$. Let $u\le\theta$, and suppose that every pair $(v,\theta)$ with $v\in[u,\theta]$ lies in the effective domain $\mathcal D_x$ (where $I_x$ is finite nearby). Then
--
--   $$D_x(u;\theta)\le0.$$
--
--   The rate function is convex in $u$ with its minimum value $0$ at the mean, so it is nonincreasing to the left of the mean. In equation (10), $N^n_xD^n_x(u)+N^n_yD^n_y(u)=0$, with $\theta^n_y\le u\le\theta^n_x$, this lemma and its mirror image say that the two terms have opposite signs. This is what makes (10) solvable between the two sample means and makes $u^n_{x,y}$ a minimiser in (11).
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3371 (D_x = dI_x/du, equations (9)-(10)) and §4 p. 3373 (I_x(u;theta) has its unique zero at u = theta)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

/-- Left of the mean the derivative of the rate function is nonpositive: if `u ≤ θ` and
`[u, θ] × {θ}` lies in the effective domain, then `D_x(u;θ) ≤ 0`. -/
theorem rateD_nonpos_of_le {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hint : Integrable id (Fam x θ))
    (hmean : ∫ t, t ∂(Fam x θ) = θ) (u : ℝ) (hu : u ≤ θ)
    (hdom : ∀ v ∈ Icc u θ, (v, θ) ∈ effDom Fam x) : rateD Fam x u θ ≤ 0 := by sorry

end BOLDSelect.Balance
