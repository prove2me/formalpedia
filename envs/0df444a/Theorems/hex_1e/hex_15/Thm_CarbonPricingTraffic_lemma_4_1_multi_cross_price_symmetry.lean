-- Prove2me | Theorems.hex_1e.hex_15.Thm_CarbonPricingTraffic_lemma_4_1_multi_cross_price_symmetry
-- name    : CarbonPricingTraffic.lemma_4_1_multi_cross_price_symmetry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:16:48.802781+00:00
-- url     : https://prove2.me/theorems/1e15cf78-9d43-5455-ba5b-1942b0d97b50
-- title:
--   Several pollutants: cross-price effects on emissions are symmetric
-- statement:
--   Raising the price of pollutant $k$ changes the emissions of pollutant $j$ at exactly the same rate as raising the price of pollutant $j$ changes the emissions of pollutant $k$. This is a reciprocity law of Slutsky type for equilibrium emissions.
--
--   Let $F$ be the set of feasible flows and let $\tau$ have a convex potential $\Phi$ (Definition 4.1). Let $J$ be a finite set of pollutants with constant emission rates $g_{j,p}$, write $G_j(x) = \sum_p g_{j,p} x_p$, and let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of $c^\lambda_p = \tau_p + \sum_j \lambda_j g_{j,p}$. Let $\lambda \mapsto x(\lambda)$ be any selection with $x(\lambda) \in \mathrm{WE}(\lambda)$ for $\lambda \ge 0$, and let
--   $$
--   v(\mu) = \inf_{y \in F}\Bigl(\Phi(y) + \sum_{j} \mu_j G_j(y)\Bigr)
--   $$
--   be the value function. Assume three things:
--
--   1. $\lambda \in \mathbb{R}^J$ has all coordinates positive.
--   2. $v$ is differentiable at every point of some neighbourhood of $\lambda$.
--   3. The emission map $\mu \mapsto (G_j(x(\mu)))_j$ is differentiable at $\lambda$ with derivative $M$.
--
--   Then $M$ is symmetric:
--   $$
--   \frac{\partial\, G_j(x(\cdot))}{\partial \lambda_k}(\lambda) = \frac{\partial\, G_k(x(\cdot))}{\partial \lambda_j}(\lambda) \qquad \text{for all } j, k \in J .
--   $$
--
--   The source's Lemma 4.1 and Remark 4.1 concern how emissions respond to the price. With several pollutants, the cross-price responses can have either sign: pricing one exhaust can increase another. This theorem shows that they are nevertheless reciprocal. Together with [lemma_4_1_multi_emission_jacobian_nsd](p2m:theorem/8822ec5d-d237-58f9-9620-424e1702eab4), the price Jacobian of the emissions is a symmetric negative semidefinite matrix: the Hessian of the concave value function of [lemma_4_1_multi_value_function](p2m:theorem/5ec3d9c9-eaaf-53f4-9218-d329eeccd472).
--
--   **Formalization Note.** Differentiability of $v$ near $\lambda$ and of the emission map at $\lambda$ are hypotheses (Fréchet derivatives on $\mathbb{R}^J$). They hold, for instance, on the interior of a region where the equilibrium is unique and depends smoothly on the price. The selection $x(\cdot)$ is arbitrary.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Proposition 4.1 (p. 18); Lemma 4.1 and Remark 4.1 (p. 25). Reciprocity of cross-price emission responses for several pollutants.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

open Filter Topology

namespace CarbonPricingTraffic

/-- **Several pollutants: cross-price effects on equilibrium emissions are symmetric**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2:
Proposition 4.1, p. 18; Lemma 4.1 and Remark 4.1, p. 25; here for a price vector of several
pollutants). Let `τ` have a convex potential `Φ` on `F`, let the externalities be constant,
`g_{j,p}`, let `x(·)` select an equilibrium `x(λ) ∈ WE(λ)` for every `λ ≥ 0`, and let
`v(μ) = inf_{y ∈ F} (Φ(y) + ∑_j μ_j G_j(y))`. Let `λ` have positive coordinates, suppose `v` is
differentiable at every point of a neighbourhood of `λ`, and suppose `μ ↦ G(x(μ))` is differentiable
at `λ` with derivative `M`. Then `M` is symmetric:
`∂G_j/∂λ_k (λ) = (M e_k)_j = (M e_j)_k = ∂G_k/∂λ_j (λ)` for all pollutants `j, k`. -/
theorem lemma_4_1_multi_cross_price_symmetry (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (xf : (J → ℝ) → N.Flow)
    (hxf : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xf l ∈ N.WE τ (Inst.constExt g0) l)
    (l : J → ℝ) (hl : ∀ j, 0 < l j)
    (hv : ∀ᶠ μ in 𝓝 l, DifferentiableAt ℝ (fun μ : J → ℝ =>
      sInf ((fun y => Φ y + ∑ j, μ j * Inst.totalExt (Inst.constExt g0) j y) '' N.feasible)) μ)
    (M : (J → ℝ) →L[ℝ] (J → ℝ))
    (hM : HasFDerivAt (fun μ j => Inst.totalExt (Inst.constExt g0) j (xf μ)) M l) :
    ∀ j k, M (Pi.single k 1) j = M (Pi.single j 1) k := by sorry

end CarbonPricingTraffic
