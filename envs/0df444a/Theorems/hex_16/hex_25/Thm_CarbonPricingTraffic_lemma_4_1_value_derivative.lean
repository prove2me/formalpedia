-- Prove2me | Theorems.hex_16.hex_25.Thm_CarbonPricingTraffic_lemma_4_1_value_derivative
-- name    : CarbonPricingTraffic.lemma_4_1_value_derivative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:29:20.37171+00:00
-- url     : https://prove2.me/theorems/16254a05-7a3d-5772-a7d3-b651cc5287df
-- title:
--   Total externality equals $v'(\lambda)$ where the value function is differentiable
-- statement:
--   Assume a single externality class with constant externality factors $g_{i,p}\ge0$, and travel times $\tau$ with a convex potential $\Phi$ on the feasible set $F$. Let
--   $$
--   v(\lambda)=\inf_{y\in F}\ \bigl(\Phi(y)+\lambda\,G(y)\bigr)
--   $$
--   be the value function. If $v$ is differentiable at a price $\lambda>0$, then every Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ satisfies
--   $$
--   G(x)=v'(\lambda).
--   $$
--
--   In particular, the total externality is the same for all equilibria at every price where $v$ is differentiable. Since $v$ is concave, this is the case at all but countably many prices. The statement complements the value-function view of Lemma 4.1: the total-externality curve $\lambda\mapsto G(x(\lambda))$ is the derivative of the concave function $v$ wherever that derivative exists.
-- source:
--   Complement to Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25 (Danskin-type characterization)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Total externality as the derivative of the value function** (Danskin-type complement to
Lemma 4.1 of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, p. 25). Assume `|J| = 1`, `τ` has a convex potential `Φ` and the externality
factors `g_{i,p} ≥ 0` are constant, and let `v(λ) = inf_{y ∈ F} Φ(y) + λ G(y)`. If `v` is
differentiable at a price `λ > 0` with derivative `v'(λ)`, then every Wardrop equilibrium
`x ∈ WE(λ)` has total externality `G(x) = v'(λ)`. -/
theorem lemma_4_1_value_derivative (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (t : ℝ) (ht : 0 < t) (D : ℝ)
    (hD : HasDerivAt (fun s => sInf ((fun y => Φ y + s * N.G1 g0 y) '' N.feasible)) D t) :
    ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x = D := by sorry

end CarbonPricingTraffic
