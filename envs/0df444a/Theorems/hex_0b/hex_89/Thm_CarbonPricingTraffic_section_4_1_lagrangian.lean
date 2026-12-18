-- Prove2me | Theorems.hex_0b.hex_89.Thm_CarbonPricingTraffic_section_4_1_lagrangian
-- name    : CarbonPricingTraffic.section_4_1_lagrangian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:56:32.647947+00:00
-- url     : https://prove2.me/theorems/0b893d1b-40d7-5994-9435-7561ad9ef576
-- title:
--   Section 4.1: convexity of $\Phi_\lambda$, KKT complementarity, and budget respect
-- statement:
--   Let $X$ be a real vector space, $F\subseteq X$, and let $\Phi:X\to\mathbb R$ and $\Psi_j,G_j:X\to\mathbb R$ ($j\in J$, $J$ finite) be functions. Let $\alpha_j,\beta_j,B_j\in\mathbb R$, and define the Lagrangian of (P)
--   $$
--   L(\lambda,x)=\Phi(x)+\sum_{j\in J}\lambda_j\bigl(\alpha_j\Psi_j(x)+\beta_j-B_j\bigr).
--   $$
--
--   1. **Convex potential of $c^\lambda$ (p. 19).** If $\Phi$ and every $\Psi_j$ are convex on $F$ and $\lambda\in\mathbb R^J_{\ge0}$, then $\Phi_\lambda=\Phi+\sum_j\lambda_j\Psi_j$ is convex on $F$.
--   2. **KKT value (proof of Theorem 4.1 (ii)).** Let $\lambda^*\ge0$ and $x^*\in F$ be feasible for (P), i.e. $\alpha_j\Psi_j(x^*)+\beta_j\le B_j$ for all $j$. Suppose $\Phi(x^*)\le L(\lambda^*,x)$ for all $x\in F$, i.e. $\inf_{x\in F}L(\lambda^*,x)\ge\Phi(x^*)$. Then $L(\lambda^*,x^*)=\Phi(x^*)$, complementarity
--   $$
--   \lambda^*_j\bigl(\alpha_j\Psi_j(x^*)+\beta_j-B_j\bigr)=0\qquad(j\in J)
--   $$
--   holds (so $\lambda^*_j=0$ for every inactive constraint), and $x^*$ minimizes $L(\lambda^*,\cdot)$ over $F$.
--   3. **Budgets respected (proof of Theorem 4.1 (i)).** If $G_j\le\alpha_j\Psi_j+\beta_j$ on $F$ and $x^*\in F$ is feasible for (P), then $G_j(x^*)\le B_j$ for all $j$.
--
--   These are the elementary convex-optimization steps behind Theorem 4.1. Together with Proposition 4.1, the first two show that an optimal solution of (P) with a KKT multiplier $\lambda^*$ is a Wardrop equilibrium for the prices $(\alpha_j\lambda^*_j)_j$. The third shows that such an equilibrium respects the budget $B$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 19 (potential Φ_λ) and proof of Theorem 4.1, Statements (i) and (ii), pp. 19-20

import Mathlib

namespace CarbonPricingTraffic

/-- **Lagrangian steps in Section 4.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing
in Traffic Networks, arXiv:2508.09280v2, pp. 19–20). Let `L(λ, x) = Φ(x) + ∑_j λ_j (α_j Ψ_j(x) + β_j - B_j)`.
1. (p. 19) If `Φ` and all `Ψ_j` are convex on `F` and `λ ≥ 0`, then `Φ + ∑_j λ_j Ψ_j` is convex on `F`.
2. (proof of Theorem 4.1 (ii)) If `x* ∈ F` is feasible for (P) and `Φ(x*) ≤ L(λ*, x)` for all
   `x ∈ F` (the KKT value equals `Φ(x*)`), then `L(λ*, x*) = Φ(x*)`, complementarity
   `λ*_j (α_j Ψ_j(x*) + β_j - B_j) = 0` holds for every `j`, and `x*` minimizes `L(λ*, ·)` on `F`.
3. (proof of Theorem 4.1 (i)) If `G_j ≤ α_j Ψ_j + β_j` on `F`, then `x*` respects `B`. -/
theorem section_4_1_lagrangian {X J : Type} [AddCommGroup X] [Module ℝ X] [Fintype J]
    (F : Set X) (Φ : X → ℝ) (Ψ G : J → X → ℝ) (α β B : J → ℝ) :
    ((ConvexOn ℝ F Φ) → (∀ j, ConvexOn ℝ F (Ψ j)) → ∀ lam : J → ℝ, (∀ j, 0 ≤ lam j) →
      ConvexOn ℝ F (fun x => Φ x + ∑ j, lam j * Ψ j x)) ∧
    (∀ (lam : J → ℝ) (xs : X), (∀ j, 0 ≤ lam j) → xs ∈ F →
      (∀ j, α j * Ψ j xs + β j ≤ B j) →
      (∀ x ∈ F, Φ xs ≤ Φ x + ∑ j, lam j * (α j * Ψ j x + β j - B j)) →
      Φ xs + ∑ j, lam j * (α j * Ψ j xs + β j - B j) = Φ xs ∧
      (∀ j, lam j * (α j * Ψ j xs + β j - B j) = 0) ∧
      (∀ x ∈ F, Φ xs + ∑ j, lam j * (α j * Ψ j xs + β j - B j) ≤
        Φ x + ∑ j, lam j * (α j * Ψ j x + β j - B j))) ∧
    (∀ xs ∈ F, (∀ j, ∀ x ∈ F, G j x ≤ α j * Ψ j x + β j) →
      (∀ j, α j * Ψ j xs + β j ≤ B j) → ∀ j, G j xs ≤ B j) := by sorry

end CarbonPricingTraffic
