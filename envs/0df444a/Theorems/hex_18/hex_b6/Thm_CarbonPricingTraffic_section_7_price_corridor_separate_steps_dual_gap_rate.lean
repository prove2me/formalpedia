-- Prove2me | Theorems.hex_18.hex_b6.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_dual_gap_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_dual_gap_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:39:00.736991+00:00
-- url     : https://prove2.me/theorems/18b6b124-50cd-535c-8887-b805bda22b4b
-- title:
--   Weighted corridor pricing: monotone dual ascent and $O(1/n)$ dual gap
-- statement:
--   This result reads trial-and-error pricing with pollutant-specific step sizes and a price corridor (Section 7) as projected gradient ascent on the regulator's dual function. It gives monotone ascent and an $O(1/n)$ rate for the dual gap.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $\Phi$ be a convex potential of $\tau$. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_{w^{-1}}^2=\sum_jv_j^2/w_j$. The dual function of the emission-constrained potential minimization is
--   $$\psi(\lambda)=\inf_{y\in F}\Bigl(\Phi(y)+\sum_j\lambda_jG_j(y)\Bigr)-\sum_j\lambda_jB_j ,\qquad \lambda\in\mathbb R^J .$$
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Each pollutant has a price corridor $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Run the update clamped to the corridor, with a constant step $\alpha>0$, from any $\lambda^0$ in the corridor,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\bigl\{\underline\lambda_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   If $2\alpha C_w\le\mu$, then:
--
--   1. the dual values are nondecreasing: $\psi(\lambda^n)\le\psi(\lambda^{n+1})$ for all $n$;
--   2. for every price vector $s$ in the corridor and every $n\ge0$,
--   $$n\,\alpha\,\bigl(\psi(s)-\psi(\lambda^n)\bigr)\ \le\ \tfrac12\,\|\lambda^0-s\|_{w^{-1}}^2 .$$
--
--   Taking $s$ to be a maximizer $\lambda^*$ of $\psi$ over the corridor shows that the corridor-restricted dual gap after $n$ rounds is at most $\|\lambda^0-\lambda^*\|_{w^{-1}}^2/(2\alpha n)$. Here $\psi(\lambda)$ is the minimal potential value under price $\lambda$, corrected by the cost of the budgets, so $\psi$ is the Lagrangian dual of minimizing $\Phi$ over $F$ subject to $G_j\le B_j$, and the corridor restricts the multipliers. The bound needs no equilibrium assumption and no strong response modulus. It is the corridor counterpart of the weighted dual-gap rate for the nonnegative orthant.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The infimum is `sInf` of the image of $F$. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing with pollutant-specific steps `α w_j` as projected dual gradient ascent: for `2 α C_w ≤ μ` with `C_w = ∑_j w_j ‖g_j‖²` and `0 ≤ lo`, the dual function `ψ(λ) = inf_F (Φ + λ·G) − λ·B` is nondecreasing along the iterates, and `n α (ψ(s) − ψ(λⁿ)) ≤ (∑_j (λ⁰_j − s_j)² / w_j) / 2` for every `s` in the corridor (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Remark 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_separate_steps_dual_gap_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (α : ℝ) (hα : 0 < α) (hαC : 2 * α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    (∀ n : ℕ, ψ (lam n) ≤ ψ (lam (n + 1))) ∧
    ∀ s : J → ℝ, (∀ j, lo j ≤ s j ∧ s j ≤ hi j) → ∀ n : ℕ,
      (n : ℝ) * α * (ψ s - ψ (lam n)) ≤ (∑ j, (lam 0 j - s j) ^ 2 / w j) / 2 := by sorry

end CarbonPricingTraffic
