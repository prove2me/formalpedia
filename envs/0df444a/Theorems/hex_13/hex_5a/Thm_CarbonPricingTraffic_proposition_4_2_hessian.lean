-- Prove2me | Theorems.hex_13.hex_5a.Thm_CarbonPricingTraffic_proposition_4_2_hessian
-- name    : CarbonPricingTraffic.proposition_4_2_hessian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:05:47.729166+00:00
-- url     : https://prove2.me/theorems/135ab1c2-4f2a-5a94-8af3-cbaa2675a19a
-- title:
--   Proposition 4.2 (proof): the Jacobian of $g=\nabla\Psi$ is symmetric and positive semidefinite
-- statement:
--   Let $\Psi:\mathbb R^P\to\mathbb R$ be convex and differentiable with gradient $g$, i.e. $D\Psi(x)(v)=\langle g(x),v\rangle$. Let $g:\mathbb R^P\to\mathbb R^P$ be differentiable with Jacobian $Jg(x)$. Then for all $x,u,v\in\mathbb R^P$:
--
--   1. (symmetry) $\langle Jg(x)u,v\rangle=\langle Jg(x)v,u\rangle$;
--   2. (positive semidefiniteness) $\langle Jg(x)v,v\rangle\ge0$.
--
--   This is the first step of the forward direction of Proposition 4.2: "Since $g=\nabla\Psi$ is differentiable, the Hessian of $\Psi$, i.e. the Jacobian of $g$, is symmetric and, by convexity, positive semidefinite." Together with homogeneity of $g$, it gives the necessary conditions in Proposition 4.2.
--
--   **Formalization Note** Differentiability and convexity are assumed on all of $\mathbb R^P$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Proposition 4.2 (forward direction), p. 22

import Mathlib

namespace CarbonPricingTraffic

/-- **The forward direction in the proof of Proposition 4.2: symmetric, positive semidefinite
Jacobian** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, p. 22: "Since `g = ∇Ψ` is differentiable, the Hessian of `Ψ`, i.e. the Jacobian
of `g`, is symmetric and, by convexity, positive semidefinite"). Let `Ψ : ℝ^P → ℝ` be convex and
differentiable with gradient `g` (`DΨ(x)(v) = ⟨g(x), v⟩`), and let `g` be differentiable with
Jacobian `Jg`. Then `⟨Jg(x) u, v⟩ = ⟨Jg(x) v, u⟩` and `⟨Jg(x) v, v⟩ ≥ 0` for all `x, u, v`. -/
theorem proposition_4_2_hessian {P : Type} [Fintype P] (Ψ : (P → ℝ) → ℝ)
    (DΨ : (P → ℝ) → ((P → ℝ) →L[ℝ] ℝ)) (g : (P → ℝ) → (P → ℝ))
    (Jg : (P → ℝ) → ((P → ℝ) →L[ℝ] (P → ℝ)))
    (hΨ : ∀ x, HasFDerivAt Ψ (DΨ x) x) (hgrad : ∀ x v, DΨ x v = g x ⬝ᵥ v)
    (hg : ∀ x, HasFDerivAt g (Jg x) x) (hconv : ConvexOn ℝ Set.univ Ψ) :
    (∀ x u v, Jg x u ⬝ᵥ v = Jg x v ⬝ᵥ u) ∧ ∀ x v, 0 ≤ Jg x v ⬝ᵥ v := by sorry

end CarbonPricingTraffic
