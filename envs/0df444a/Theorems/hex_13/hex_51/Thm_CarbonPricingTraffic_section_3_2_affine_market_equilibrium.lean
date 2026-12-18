-- Prove2me | Theorems.hex_13.hex_51.Thm_CarbonPricingTraffic_section_3_2_affine_market_equilibrium
-- name    : CarbonPricingTraffic.section_3_2_affine_market_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:41:32.117356+00:00
-- url     : https://prove2.me/theorems/1351ace1-bacf-5905-87b8-a60acab22367
-- title:
--   Affine externalities: market equilibria for the budget $\frac43B$
-- statement:
--   Let the travel time function $\tau$ be continuous on $F$, and let every externality class $j\in J$ be affine,
--   $$
--   g_j(x)=A_jx+b_j,
--   $$
--   with $A_j$ symmetric positive semidefinite, $b_j\ge0$, and $g_j\ge0$ on $F$. Let $G_j(x)=\langle g_j(x),x\rangle$, and assume the budget vector $B$ is strictly feasible: some $y\in F$ has $G_j(y)<B_j$ for all $j$. Then there are prices $\lambda\in\mathbb R^J_{\ge0}$ and a Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ such that for every $j$
--   $$
--   G_j(x)\le\tfrac43B_j\qquad\text{and}\qquad\lambda_j\bigl(G_j(x)-\tfrac43B_j\bigr)=0 .
--   $$
--
--   For the affine class of Section 3.2, every $g_j$ is $(1,\tfrac14)$-smooth, so Theorem 3.4 relaxes strictly feasible budgets by the factor $\tfrac43$, the Roughgarden–Tardos price-of-anarchy bound. Here the relaxed budget $\tfrac43B$ is even attained by a market equilibrium: classes whose relaxed budget is slack carry price zero.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (affine externalities, p. 15) and Theorem 3.4, strengthened to market equilibria (Section 5.3, pp. 33-34)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Affine externalities: market equilibria for the budget `4/3 · B`** (the affine class of
Section 3.2, p. 15, of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, with Theorem 3.4 strengthened by complementary slackness as for the
market equilibria of Section 5.3, pp. 33–34). Let `τ` be continuous and let every externality
class be affine, `g_j(x) = A_j x + b_j` with `A_j` symmetric positive semidefinite, `b_j ≥ 0`
and `g_j ≥ 0` on `F`. If `B` is strictly feasible, there are prices `λ ≥ 0` and `x ∈ WE(λ)` with
`G_j(x) ≤ 4/3 · B_j` and `λ_j (G_j(x) - 4/3 · B_j) = 0` for every `j`. -/
theorem section_3_2_affine_market_equilibrium (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (A : J → N.Path → N.Path → ℝ) (hsym : ∀ j i k, A j i k = A j k i)
    (hpsd : ∀ j, ∀ v : N.Flow, 0 ≤ ∑ i, ∑ k, v i * A j i k * v k) (b : J → N.Flow)
    (hb : ∀ j ip, 0 ≤ b j ip) (hg : ∀ j, ∀ x ∈ N.feasible, ∀ ip, 0 ≤ ∑ k, A j ip k * x k + b j ip)
    (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (fun j x ip => ∑ k, A j ip k * x k + b j ip) B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧
      ∃ x ∈ N.WE τ (fun j x ip => ∑ k, A j ip k * x k + b j ip) price,
        N.Respects (fun j x ip => ∑ k, A j ip k * x k + b j ip) (fun j => 4 / 3 * B j) x ∧
        ∀ j, price j * (Inst.totalExt (fun j x ip => ∑ k, A j ip k * x k + b j ip) j x -
          4 / 3 * B j) = 0 := by sorry

end CarbonPricingTraffic
