-- Prove2me | Theorems.hex_13.hex_ea.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_affine_measurement_error
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_affine_measurement_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:18:10.068505+00:00
-- url     : https://prove2.me/theorems/13eaee88-0d27-5e62-aa93-bf364dba81b2
-- title:
--   Affine calibration error turns the cap into an effective cap (B_j - b_j) / c_j (corridor pricing)
-- statement:
--   **Under corridor trial-and-error pricing, an affine calibration error (a misestimated emission factor plus a constant offset) turns the cap $B_j$ into the effective cap $(B_j-b_j)/c_j$.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $0\le\ell_j\le h_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   The regulator's measuring instrument has a gain $c_j>0$ and an offset $b_j\in\mathbb R$:
--   $$o_{k,j}=c_j\,G_j(x(\lambda_k))+b_j .$$
--   Each pollutant has its own step size $\alpha_j>0$, and from any $\lambda_0\ge0$ the regulator runs
--   $$\lambda_{k+1,j}=\min\Big(h_j,\ \max\big(\ell_j,\ \lambda_{k,j}+\alpha_j(o_{k,j}-B_j)\big)\Big),\qquad\sum_j\alpha_jc_j\|g_j\|^2<2\mu .$$
--   Then there is a corridor equilibrium $(\bar\lambda,\bar x)$ for the effective budget $(B_j-b_j)/c_j$: $\ell\le\bar\lambda\le h$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\ge(B_j-b_j)/c_j$ whenever $\bar\lambda_j>\ell_j$, and $G_j(\bar x)\le(B_j-b_j)/c_j$ whenever $\bar\lambda_j<h_j$. Moreover $\lambda_k\to\bar\lambda$ and:
--
--   1. the true emissions converge, $G_j(x(\lambda_k))\to G_j(\bar x)$, and the measurements converge, $o_{k,j}\to c_jG_j(\bar x)+b_j$;
--   2. if $\bar\lambda_j<h_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda_k))\le(B_j-b_j)/c_j+\varepsilon$ and $o_{k,j}\le B_j+\varepsilon$;
--   3. if $\bar\lambda_j>\ell_j$, then for every $\varepsilon>0$, eventually $G_j(x(\lambda_k))\ge(B_j-b_j)/c_j-\varepsilon$ and $o_{k,j}\ge B_j-\varepsilon$.
--
--   This contains the additive bias ($c_j=1$) and the proportional error ($b_j=0$) as special cases. The measurements behave as if the cap $B_j$ were enforced, while the true emissions follow the effective cap $(B_j-b_j)/c_j$. No feasibility assumption on the budgets is needed.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (pricing rules robust to uncertain emission parameters; several pollutants); Section 1, p. 3 (ETS-II for road transport; price corridors); Section 6.1, p. 36 (edge length used as a proxy for emissions); Section 5.3, p. 33 (market equilibria of tradable credit schemes)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- With measurements c_j G_j + b_j (gain c_j > 0, offset b_j), corridor trial-and-error pricing with steps α_j and Σ α_j c_j ‖g_j‖² < 2μ converges to a corridor equilibrium for the effective budget (B_j - b_j) / c_j. -/
theorem section_7_price_corridor_separate_steps_affine_measurement_error (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (c : J → ℝ) (hc : ∀ j, 0 < c j) (b : J → ℝ) (lo hi : J → ℝ)
    (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j ≤ hi j)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * c j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hobs : ∀ k j, obs k j = c j * Inst.totalExt (Inst.constExt g) j (xs (lam k)) + b j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α j * (obs k j - B j)))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → (B j - b j) / c j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ (B j - b j) / c j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (c j * Inst.totalExt (Inst.constExt g) j xb + b j))) ∧
      (∀ j, lb j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ (B j - b j) / c j + ε ∧ obs k j ≤ B j + ε) ∧
      (∀ j, lo j < lb j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        (B j - b j) / c j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k)) ∧ B j - ε ≤ obs k j) := by sorry

end CarbonPricingTraffic
