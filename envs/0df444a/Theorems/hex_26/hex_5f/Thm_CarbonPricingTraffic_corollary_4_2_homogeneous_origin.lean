-- Prove2me | Theorems.hex_26.hex_5f.Thm_CarbonPricingTraffic_corollary_4_2_homogeneous_origin
-- name    : CarbonPricingTraffic.corollary_4_2_homogeneous_origin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:18:50.666523+00:00
-- url     : https://prove2.me/theorems/265fa21d-159b-5a41-ae04-7f6d5289fc28
-- title:
--   Corollary 4.2 (proof): homogeneous potentials at the origin
-- statement:
--   Let $\mathcal P$ be a finite index set and $\Psi:\mathbb R^{\mathcal P}\to\mathbb R$ positively homogeneous of degree $\kappa$:
--   $$
--   \Psi(s\,x)=s^{\kappa}\,\Psi(x)\qquad\text{for all }s>0,\ x\in\mathbb R^{\mathcal P}.
--   $$
--
--   1. If $\kappa\ne0$, then $\Psi(0)=0$.
--   2. If $\kappa=0$ and $\Psi$ is continuous at the origin, then $\Psi$ is constant: $\Psi(x)=\Psi(0)$ for every $x$.
--
--   In the proof of Corollary 4.2, part 1 gives $\Psi_j(0)=0$ for homogeneous potentials of positive degree, which is used to derive $\kappa_j\ge1$. Part 2 handles the degenerate degree $\kappa_j=0$: the potential is constant, so $g_j=\nabla\Psi_j=0$, and the transformation $\alpha_j=1$, $\beta_j=-\Psi_j(0)$ makes $\alpha_j\Psi_j+\beta_j=G_j$ in Theorem 4.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Corollary 4.2, pp. 22-23 ('Ψ_j is continuous and homogeneous of positive degree, we have Ψ_j(0) = 0'; 'If κ_j = 0, continuity at the origin implies that Ψ_j is constant')

import Mathlib

namespace CarbonPricingTraffic

/-- **Homogeneity at the origin in the proof of Corollary 4.2** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, pp. 22–23). Let
`Ψ : ℝ^P → ℝ` satisfy `Ψ(s x) = s^κ Ψ(x)` for all `s > 0` and all `x`.
1. If `κ ≠ 0`, then `Ψ(0) = 0` ("`Ψ_j` is homogeneous of positive degree, so `Ψ_j(0) = 0`").
2. If `κ = 0` and `Ψ` is continuous at the origin, then `Ψ` is constant, `Ψ(x) = Ψ(0)`
   ("continuity at the origin implies that `Ψ_j` is constant"). -/
theorem corollary_4_2_homogeneous_origin {P : Type} [Fintype P] (Ψ : (P → ℝ) → ℝ) (κ : ℝ)
    (hhom : ∀ s : ℝ, 0 < s → ∀ x, Ψ (s • x) = s ^ κ * Ψ x) :
    (κ ≠ 0 → Ψ 0 = 0) ∧ (κ = 0 → ContinuousAt Ψ 0 → ∀ x, Ψ x = Ψ 0) := by sorry

end CarbonPricingTraffic
