-- Prove2me | Theorems.hex_12.hex_1b.Thm_CarbonPricingTraffic_corollary_4_2_euler_transform
-- name    : CarbonPricingTraffic.corollary_4_2_euler_transform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:52:24.11626+00:00
-- url     : https://prove2.me/theorems/121bf169-6e30-53d8-8c77-1844b80096a4
-- title:
--   Corollary 4.2 (proof): Euler's identity and $\alpha\Psi+\beta=G$ for homogeneous potentials
-- statement:
--   Let $\Psi:\mathbb R^P\to\mathbb R$ be differentiable, with derivative $D\Psi(x)$, so that $\langle\nabla\Psi(x),v\rangle=D\Psi(x)(v)$. Suppose $\Psi$ is positively homogeneous of degree $\kappa\ge0$:
--   $$
--   \Psi(\alpha x)=\alpha^{\kappa}\,\Psi(x)\qquad(\alpha>0,\ x\in\mathbb R^P).
--   $$
--   Then:
--
--   1. (Euler's identity) $\langle\nabla\Psi(x),x\rangle=\kappa\,\Psi(x)$ for every $x$;
--   2. if $\kappa=0$, then $\Psi$ is constant: $\Psi(x)=\Psi(0)$;
--   3. there are $\alpha>0$ and $\beta\in\mathbb R$ with
--   $$
--   \alpha\,\Psi(x)+\beta=\langle\nabla\Psi(x),x\rangle=G(x)\qquad\text{for all }x,
--   $$
--   namely $(\alpha,\beta)=(\kappa,0)$ for $\kappa>0$ and $(\alpha,\beta)=(1,-\Psi(0))$ for $\kappa=0$.
--
--   These are the steps of statement 2 in the proof of Corollary 4.2. They show that the total externality $G_j$ of an externality with a homogeneous convex potential is an affine transform of that potential, so Theorem 4.1 (iii) applies.
--
--   **Formalization Note** Differentiability and homogeneity are assumed on all of $\mathbb R^P$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Corollary 4.2, statement 2, p. 23

import Mathlib

namespace CarbonPricingTraffic

/-- **Euler's identity and the transformation in the proof of Corollary 4.2, statement 2**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, p. 23). Let `Ψ : ℝ^P → ℝ` be differentiable with derivative `DΨ`, and
positively homogeneous of degree `κ ≥ 0`: `Ψ(α x) = α^κ Ψ(x)` for `α > 0`. Then
1. (Euler) `⟨∇Ψ(x), x⟩ = DΨ(x)(x) = κ Ψ(x)` for all `x`;
2. if `κ = 0`, then `Ψ` is constant, `Ψ(x) = Ψ(0)`;
3. there are `α > 0` and `β` with `α Ψ(x) + β = ⟨∇Ψ(x), x⟩ = G(x)` for all `x`, namely
   `(α, β) = (κ, 0)` if `κ > 0` and `(α, β) = (1, -Ψ(0))` if `κ = 0`. -/
theorem corollary_4_2_euler_transform {P : Type} [Fintype P] (Ψ : (P → ℝ) → ℝ)
    (DΨ : (P → ℝ) → ((P → ℝ) →L[ℝ] ℝ)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hD : ∀ x, HasFDerivAt Ψ (DΨ x) x)
    (hhom : ∀ α : ℝ, 0 < α → ∀ x, Ψ (α • x) = α ^ κ * Ψ x) :
    (∀ x, DΨ x x = κ * Ψ x) ∧ (κ = 0 → ∀ x, Ψ x = Ψ 0) ∧
    ∃ a b : ℝ, 0 < a ∧ ∀ x, a * Ψ x + b = DΨ x x := by sorry

end CarbonPricingTraffic
