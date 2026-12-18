-- Prove2me | Theorems.hex_42.hex_52.Thm_CarbonPricingTraffic_section_4_1_constant_externalities
-- name    : CarbonPricingTraffic.section_4_1_constant_externalities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:14:23.177234+00:00
-- url     : https://prove2.me/theorems/425253a0-13d9-5eb6-90e0-78a548b8297a
-- title:
--   Theorem 4.1 for constant externalities: optimal solutions of (P) implement every feasible budget
-- statement:
--   This is the "constant externalities" instance of Theorem 4.1.
--
--   Assume the travel times $\tau$ have a convex potential $\Phi$ on the feasible set $F$, and every externality function is constant, $g_{i,p,j}(x)=g_{i,p,j}\ge0$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$ is linear. With the choice $\alpha_j\Psi_j+\beta_j=G_j$ ($\alpha_j=1$, $\beta_j=0$), the program (P) becomes
--   $$
--   \min_{x\in F}\ \Phi(x)\qquad\text{s.t.}\quad G_j(x)\le B_j\quad\text{for all } j\in J .
--   $$
--   Let $B\in\mathbb R^J_{\ge0}$ be a feasible budget vector. Then:
--
--   1. (P) has an optimal solution;
--   2. there is a price vector $\lambda\in\mathbb R^J_{\ge0}$ such that every optimal solution $x$ of (P) is a Wardrop equilibrium, $x\in\mathrm{WE}(\lambda)$, and respects $B$.
--
--   The constraint functions $G_j$ are affine, so the Slater-type condition (iii) of Theorem 4.1 holds trivially and a KKT multiplier exists. For a given feasible budget, optimal solutions of (P) are therefore implementable flows respecting $B$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.1, paragraph 'Constant externalities', pp. 20-21

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Theorem 4.1 for constant externalities** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.1, paragraph "Constant externalities",
pp. 20-21). Assume `τ` has a convex potential `Φ` and all externality functions are constant,
`g_{i,p,j}(x) = g0_j(i,p) ≥ 0`. Choose `α_j Ψ_j + β_j = G_j` in (P), so (P) reads
`min_{x ∈ F} Φ(x)` s.t. `G_j(x) ≤ B_j`. Then for every feasible budget vector `B`, condition (iii) of
Theorem 4.1 holds trivially, (P) has an optimal solution, and a single price vector `λ ≥ 0`
implements every optimal solution of (P): each lies in `WE(λ)` and respects `B`. -/
theorem section_4_1_constant_externalities (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) (B : J → ℝ)
    (hB : N.BudgetFeasible (Inst.constExt g0) B) :
    (∃ x, N.IsOptimalP Φ (fun j y => Inst.totalExt (Inst.constExt g0) j y) B x) ∧
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧
      ∀ x, N.IsOptimalP Φ (fun j y => Inst.totalExt (Inst.constExt g0) j y) B x →
        x ∈ N.WE τ (Inst.constExt g0) price ∧ N.Respects (Inst.constExt g0) B x := by sorry

end CarbonPricingTraffic
