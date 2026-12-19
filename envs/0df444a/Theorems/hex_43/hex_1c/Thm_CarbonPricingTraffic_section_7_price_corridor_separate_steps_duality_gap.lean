-- Prove2me | Theorems.hex_43.hex_1c.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_duality_gap
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_duality_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:43:13.94048+00:00
-- url     : https://prove2.me/theorems/431cbccc-72b7-51f7-9442-1edad7c2191f
-- title:
--   Weighted corridor pricing: equilibrium prices maximize the dual, $O(1/n)$ gap
-- statement:
--   This result gives the dual meaning of a price-corridor equilibrium (Section 7). The equilibrium price maximizes the dual function over the corridor, and the corridor-clamped trial-and-error prices with pollutant-specific step sizes approach this maximum at rate $O(1/n)$.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $\Phi$ be a convex potential of $\tau$. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_{w^{-1}}^2=\sum_jv_j^2/w_j$. The dual function is
--   $$\psi(\lambda)=\inf_{y\in F}\Bigl(\Phi(y)+\sum_j\lambda_jG_j(y)\Bigr)-\sum_j\lambda_jB_j ,\qquad \lambda\in\mathbb R^J .$$
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Run the corridor-clamped update with a constant step $\alpha>0$ from any $\lambda^0$ in the corridor,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\bigl\{\underline\lambda_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   If $2\alpha C_w\le\mu$, then:
--
--   1. $\psi(\lambda^*)=\Phi(x^*)+\sum_j\lambda^*_j\bigl(G_j(x^*)-B_j\bigr)$;
--   2. $\psi(s)\le\psi(\lambda^*)$ for every $s$ in the corridor;
--   3. for every $n\ge0$,
--   $$0\ \le\ \psi(\lambda^*)-\psi(\lambda^n)\qquad\text{and}\qquad n\,\alpha\,\bigl(\psi(\lambda^*)-\psi(\lambda^n)\bigr)\ \le\ \tfrac12\,\|\lambda^0-\lambda^*\|_{w^{-1}}^2 .$$
--
--   Item 1 shows that the dual value equals the equilibrium potential plus the net revenue from over- and under-shooting the budgets. In the orthant case ($\underline\lambda=0$, $\overline\lambda=\infty$) this net revenue vanishes by complementary slackness. Item 2 identifies corridor equilibria as maximizers of the dual function over the corridor.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The infimum is `sInf` of the image of $F$. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Dual characterization of a corridor equilibrium `(λ*, x*)` and the dual gap of corridor-clamped trial-and-error pricing with steps `α w_j`: `ψ(λ*) = Φ(x*) + λ*·(G(x*) − B)`, `ψ(s) ≤ ψ(λ*)` for every `s` in the corridor, and `0 ≤ n α (ψ(λ*) − ψ(λⁿ)) ≤ (∑_j (λ⁰_j − λ*_j)² / w_j) / 2` for `2 α C_w ≤ μ` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Remark 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_separate_steps_duality_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (α : ℝ) (hα : 0 < α) (hαC : 2 * α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    ψ ls = Φ xstar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xstar - B j) ∧
    (∀ s : J → ℝ, (∀ j, lo j ≤ s j ∧ s j ≤ hi j) → ψ s ≤ ψ ls) ∧
    ∀ n : ℕ, 0 ≤ ψ ls - ψ (lam n) ∧
      (n : ℝ) * α * (ψ ls - ψ (lam n)) ≤ (∑ j, (lam 0 j - ls j) ^ 2 / w j) / 2 := by sorry

end CarbonPricingTraffic
