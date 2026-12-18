-- Prove2me | Theorems.hex_44.hex_6b.Thm_CarbonPricingTraffic_section_5_3_market_prices_compact
-- name    : CarbonPricingTraffic.section_5_3_market_prices_compact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:01:30.101128+00:00
-- url     : https://prove2.me/theorems/446bf743-accb-5426-a723-e094f45f12ae
-- title:
--   Market equilibrium prices form a nonempty compact set
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$. Let the travel time function $\tau$ be continuous on the set $F$ of feasible flows, and let the budget vector $B\in\mathbb R^J$ be strictly feasible: some $y\in F$ has $G_j(y)<B_j$ for all $j$. Call $\lambda\in\mathbb R^J$ a *market equilibrium price vector* if $\lambda\ge0$ and some $x\in\mathrm{WE}(\lambda)$ satisfies, for all $j\in J$,
--   $$
--   G_j(x)\le B_j\qquad\text{and}\qquad\lambda_j\bigl(G_j(x)-B_j\bigr)=0 .
--   $$
--   Then the set $\Lambda^{\mathrm{ME}}\subseteq\mathbb R^J_{\ge0}$ of market equilibrium price vectors is nonempty and compact.
--
--   For a single class and travel times with a convex potential, Lemma 5.6 shows that this set is a closed interval $[\underline\lambda,\overline\lambda]$. The present statement keeps closedness (as in Claim 5.1) and adds boundedness and existence for several classes and merely continuous travel times. The bound comes from the strict feasibility of $B$, since $\overline\lambda=\infty$ can only occur at the minimal budget.
--
--   **Formalization Note.** Constant externalities are `Inst.constExt g0`; strict feasibility is `StrictlyRespects` at a feasible flow.
-- source:
--   Multi-class generalization of Lemma 5.6 and Claim 5.1 in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33-34

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The market equilibrium prices form a nonempty compact set** (multi-class version of the
structure of market equilibrium prices, Lemma 5.6 and Claim 5.1, Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34). Let
`τ` be continuous on `F`, let the externalities be constant, `g_{i,p,j} = g0 j (i,p)`, and let the
budget vector `B` be strictly feasible. Then the set of market equilibrium price vectors
`{λ ∈ ℝ^J_{≥0} | ∃ x ∈ WE(λ), x respects B and λ_j (G_j(x) - B_j) = 0 for all j}`
is nonempty and compact. -/
theorem section_5_3_market_prices_compact (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (Inst.constExt g0) B y) :
    {price : J → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0}.Nonempty ∧
      IsCompact {price : J → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0} := by sorry

end CarbonPricingTraffic
