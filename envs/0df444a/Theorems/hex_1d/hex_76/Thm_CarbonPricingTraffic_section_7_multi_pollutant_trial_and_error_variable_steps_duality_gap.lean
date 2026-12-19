-- Prove2me | Theorems.hex_1d.hex_76.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_variable_steps_duality_gap
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_variable_steps_duality_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:10:22.758841+00:00
-- url     : https://prove2.me/theorems/1d7610db-5d64-5663-b11d-39271a81d990
-- title:
--   Variable steps: strong duality and duality gap $O(1/A_n)$
-- statement:
--   This result gives the primal–dual meaning of multi-pollutant trial-and-error pricing. It is the variable-step version: at a market equilibrium strong duality holds, and the duality gap of the iterates is at most $O(1/A_n)$, where $A_n$ is the sum of the steps used so far.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), and let $\Phi$ be a convex potential of $\tau$. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. The dual function is
--   $$\psi(\lambda)=\inf_{y\in F}\Bigl(\Phi(y)+\sum_j\lambda_jG_j(y)\Bigr)-\sum_j\lambda_jB_j ,\qquad \lambda\in\mathbb R^J .$$
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Run the projected update with steps $\alpha_k>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_k\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\},$$
--   and write $A_n=\sum_{k=0}^{n-1}\alpha_k$. If $2\alpha_kC\le\mu$ for every $k$, then:
--
--   1. (strong duality) $\psi(\lambda^*)=\Phi(x^*)$;
--   2. (weak duality) $\psi(m)\le\Phi(x^*)$ for every $m\ge0$;
--   3. for every $n\ge0$,
--   $$0\ \le\ \Phi(x^*)-\psi(\lambda^n)\qquad\text{and}\qquad A_n\bigl(\Phi(x^*)-\psi(\lambda^n)\bigr)\ \le\ \tfrac12\,\|\lambda^0-\lambda^*\|^2 .$$
--
--   So the market equilibrium price maximizes the dual function over $\lambda\ge0$, the maximum is the potential value $\Phi(x^*)$ of the equilibrium flow, and the dual values of the trial-and-error prices approach it from below, with gap at most $\|\lambda^0-\lambda^*\|^2/(2A_n)$. The gap tends to $0$ whenever $\sum_k\alpha_k=\infty$, so the regulator may use diminishing steps. With a constant step, $A_n=n\alpha$ recovers the constant-step bound.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The infimum is `sInf` of the image of $F$. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Strong and weak duality at a market equilibrium, `ψ(λ*) = Φ(x*)` and `ψ(m) ≤ Φ(x*)` for `m ≥ 0`, and for multi-pollutant trial-and-error pricing with variable steps `α_k`, `2 α_k C ≤ μ`: `0 ≤ Φ(x*) − ψ(λⁿ)` and `(∑_{k<n} α_k) (Φ(x*) − ψ(λⁿ)) ≤ ‖λ⁰ − λ*‖² / 2` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_variable_steps_duality_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, 2 * α k * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    ψ ls = Φ xstar ∧ (∀ m : J → ℝ, (∀ j, 0 ≤ m j) → ψ m ≤ Φ xstar) ∧
    ∀ n : ℕ, 0 ≤ Φ xstar - ψ (lam n) ∧
      (∑ k ∈ Finset.range n, α k) * (Φ xstar - ψ (lam n)) ≤ (∑ j, (lam 0 j - ls j) ^ 2) / 2 := by sorry

end CarbonPricingTraffic
