-- Prove2me | Theorems.hex_41.hex_0d.Thm_CarbonPricingTraffic_corollary_4_2_factor
-- name    : CarbonPricingTraffic.corollary_4_2_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:56:23.773234+00:00
-- url     : https://prove2.me/theorems/410dc487-8e6b-5db1-af01-daf348d06045
-- title:
--   Homogeneous convex potentials: $\sigma(\mathcal C_{\mathrm{hom}})\le R(\mathcal C_{\mathrm{hom}})\le 1$
-- statement:
--   Let $\mathcal C_{\mathrm{hom}}$ be the class of externality functions $c:F\to\mathbb R^P_{\ge0}$ (over all instances) that are continuous on $F$ and admit a convex potential $\Psi$ which is positively homogeneous of some degree $\kappa\ge0$, i.e. $\Psi(sx)=s^\kappa\Psi(x)$ for $s>0$ and $x\ge0$. Then
--   $$
--   \sigma(\mathcal C_{\mathrm{hom}})\;\le\;R(\mathcal C_{\mathrm{hom}})\;\le\;1,
--   $$
--   where $R$ is the smoothness bound of Section 3.2 and $\sigma$ is the implementability factor.
--
--   This is the class-level form of Corollary 4.2, statement 1. For homogeneous convex potentials every strictly feasible budget is implementable without relaxation, because each such function is $(\alpha,\beta)$-smooth with $\alpha/(1-\beta)=1$. Examples include constant externalities ($\kappa=1$) and monomials of the edge loads.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.2 (p. 16) and the proof of Corollary 4.2, statement 1 (p. 22)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Implementability factor of externalities with homogeneous convex potentials** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.2,
p. 16, and the proof of Corollary 4.2, statement 1, p. 22). Let `C_hom` be the class of functions
`c : F → ℝ^P_{≥0}` that are continuous on `F` and have a convex potential which is positively
homogeneous of some degree `κ ≥ 0`. Then `σ(C_hom) ≤ R(C_hom) ≤ 1`: every such function is
`(α, β)`-smooth with `α/(1 − β) = 1`, and no relaxation of strictly feasible budgets is needed. -/
theorem corollary_4_2_factor :
    implementabilityFactor (fun N c => ContinuousOn c N.feasible ∧
        (∀ x ∈ N.feasible, ∀ ip, 0 ≤ c x ip) ∧
        ∃ (Ψ : N.Flow → ℝ) (κ : ℝ), 0 ≤ κ ∧ IsConvexPotential N.feasible Ψ c ∧
          PosHomogeneous Ψ κ) ≤
      smoothnessBound (fun N c => ContinuousOn c N.feasible ∧
        (∀ x ∈ N.feasible, ∀ ip, 0 ≤ c x ip) ∧
        ∃ (Ψ : N.Flow → ℝ) (κ : ℝ), 0 ≤ κ ∧ IsConvexPotential N.feasible Ψ c ∧
          PosHomogeneous Ψ κ) ∧
    smoothnessBound (fun N c => ContinuousOn c N.feasible ∧
        (∀ x ∈ N.feasible, ∀ ip, 0 ≤ c x ip) ∧
        ∃ (Ψ : N.Flow → ℝ) (κ : ℝ), 0 ≤ κ ∧ IsConvexPotential N.feasible Ψ c ∧
          PosHomogeneous Ψ κ) ≤ 1 := by sorry

end CarbonPricingTraffic
