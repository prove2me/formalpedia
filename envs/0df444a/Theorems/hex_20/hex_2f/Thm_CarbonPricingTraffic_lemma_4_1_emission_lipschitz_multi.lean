-- Prove2me | Theorems.hex_20.hex_2f.Thm_CarbonPricingTraffic_lemma_4_1_emission_lipschitz_multi
-- name    : CarbonPricingTraffic.lemma_4_1_emission_lipschitz_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:49:23.631716+00:00
-- url     : https://prove2.me/theorems/202f41a3-87b8-5eca-bd54-89eae76f181d
-- title:
--   Strongly monotone travel times: each pollutant's emissions are Lipschitz in the price vector
-- statement:
--   Under strongly monotone travel times, a small change in the price vector can change the equilibrium emissions of each pollutant only by a proportionally small amount. The constant is explicit.
--
--   Let $F$ be the set of feasible flows and let the travel times $\tau$ be $\mu$-strongly monotone on $F$ for some $\mu > 0$:
--   $$
--   \mu\, \|x - y\|^2 \le \langle \tau(x) - \tau(y),\, x - y\rangle \qquad (x, y \in F).
--   $$
--   Let $J$ be a finite set of pollutants with constant emission rates $g_{j,p}$, write $G_j(x) = \sum_p g_{j,p} x_p$, and let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of $c^\lambda_p = \tau_p + \sum_k \lambda_k g_{k,p}$. If $x_1 \in \mathrm{WE}(\lambda_1)$ and $x_2 \in \mathrm{WE}(\lambda_2)$, then for every pollutant $j$
--   $$
--   \mu^2\,\bigl(G_j(x_2) - G_j(x_1)\bigr)^2 \le \|g_j\|^2 \cdot \Bigl\|\sum_{k \in J} (\lambda_{2,k} - \lambda_{1,k})\, g_k\Bigr\|^2 ,
--   $$
--   where $\|g_j\|^2 = \sum_p g_{j,p}^2$ and the norm on the right is the Euclidean norm on $\mathbb{R}^P$. In particular,
--   $$
--   |G_j(x_2) - G_j(x_1)| \le \frac{\|g_j\| \cdot \|\sum_k \Delta\lambda_k\, g_k\|}{\mu} .
--   $$
--
--   Lemma 4.1 and Remark 4.1 of the source describe the direction in which emissions respond to the price. This theorem bounds the size of the response, for every pollutant separately and for arbitrary changes of the price vector. It shows that the emission map $\lambda \mapsto G(x(\lambda))$ is Lipschitz continuous, which underlies the continuity arguments of Section 4.3 and makes binary search over prices numerically stable.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Lemma 4.1 and Remark 4.1 (p. 25); Section 4.3 (p. 25). Quantitative sensitivity of emissions to the price vector.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strongly monotone travel times, several pollutants: each pollutant's equilibrium emissions are
Lipschitz in the price vector** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2: Lemma 4.1 and Remark 4.1, p. 25, on how the externality responds to
the price; Section 4.3, p. 25, on the equilibrium curve for strictly increasing travel times). Let
`τ` be `μ`-strongly monotone on `F`, let the externalities be constant, `g_{j,p}`, and let
`x₁ ∈ WE(λ₁)` and `x₂ ∈ WE(λ₂)`. Then for every pollutant `j`,
`μ² (G_j(x₂) − G_j(x₁))² ≤ ‖g_j‖² · ‖∑_k (λ₂,k − λ₁,k) g_k‖²`. -/
theorem lemma_4_1_emission_lipschitz_multi (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂) :
    ∀ j, μ ^ 2 * (Inst.totalExt (Inst.constExt g0) j x₂ -
        Inst.totalExt (Inst.constExt g0) j x₁) ^ 2 ≤
      (∑ ip, g0 j ip ^ 2) * ∑ ip, (∑ k, (l₂ k - l₁ k) * g0 k ip) ^ 2 := by sorry

end CarbonPricingTraffic
