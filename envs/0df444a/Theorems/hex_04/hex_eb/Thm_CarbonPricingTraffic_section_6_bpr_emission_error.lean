-- Prove2me | Theorems.hex_04.hex_eb.Thm_CarbonPricingTraffic_section_6_bpr_emission_error
-- name    : CarbonPricingTraffic.section_6_bpr_emission_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:55:09.669526+00:00
-- url     : https://prove2.me/theorems/04eb93b1-1f42-5f93-99c0-037a9528c85e
-- title:
--   Emission error of Frank–Wolfe approximate equilibria in BPR networks
-- statement:
--   The total-emission curves of Section 6.2 are computed from approximate equilibria. At each sampled price the Frank–Wolfe method stops at a small relative gap (Section 6, p. 35), the networks carry BPR travel times (equation (15)), and emissions are measured with constant per-edge factors (edge length as a proxy). This theorem bounds the resulting error in total emission in terms of the gap.
--
--   **Setting.** Let $E$ be a finite set of edges, and write $e\in p$ if path $p$ of commodity $i$ uses edge $e$. Edge loads are $z_e=\sum_{(i,p):\,e\in p}z_{i,p}$. Path costs are
--   $$c_{i,p}(z)=\sum_{e\in p}\Bigl(\alpha_e\bigl(1+\beta_e(z_e/\gamma_e)^4\bigr)+\theta_e\Bigr),$$
--   with arbitrary constant edge charges $\theta_e$ (e.g. $\lambda g_e$ for a carbon price $\lambda$). Let $0\le\kappa\le\alpha_e\beta_e/\gamma_e^4$ for every edge. Let $g_e\ge0$ be emission factors and
--   $$G(z)=\sum_{e\in E}g_e\,z_e$$
--   the total emission. The Frank–Wolfe gap of a feasible flow $x$ is $\mathrm{gap}(x)=\sum_{(i,p)}c_{i,p}(x)x_{i,p}-\sum_i d_i\min_p c_{i,p}(x)$.
--
--   **Statement.** If $x^*$ is a Wardrop equilibrium for $c$ and $x$ is any feasible flow, then
--   $$\kappa\,\bigl|G(x)-G(x^*)\bigr|^5\le\Bigl(\sum_{e\in E}g_e\Bigr)^5\,\mathrm{gap}(x).$$
--
--   Equivalently, when $\kappa>0$,
--   $$|G(x)-G(x^*)|\le\Bigl(\sum_e g_e\Bigr)\bigl(\mathrm{gap}(x)/\kappa\bigr)^{1/5}.$$
--   The equilibrium total emission is unique, since the BPR functions are strictly increasing when $\kappa>0$. So each plotted emission value is within this computable distance of the exact value of the emission curve at that price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35, eq. (15) and Frank-Wolfe relative-gap stopping rule; Section 6.2 total-emission curves (Figures 4-6)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Emission error of approximate equilibria in BPR networks** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35: edge emission
factors `g_e ≥ 0` (edge length as a proxy), BPR travel times (eq. (15)) and Frank–Wolfe terminated at
a small relative gap; the total-emission curves of Section 6.2 are evaluated at these approximate
flows). In the setting of `section_6_bpr_gap_load_distance` (BPR edge costs plus constant charges
`θ_e`, `0 ≤ κ ≤ α_e β_e / γ_e^4`), let `g_e ≥ 0` be emission factors and `G(z) = ∑_e g_e z_e` the total
emission. If `x*` is a Wardrop equilibrium and `x` is feasible, then
`κ |G(x) − G(x*)|^5 ≤ (∑_e g_e)^5 · gap(x)`. -/
theorem section_6_bpr_emission_error (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α β γ θ g : E → ℝ) (κ : ℝ)
    (hκ : 0 ≤ κ) (hκe : ∀ e, κ ≤ α e * β e / γ e ^ 4) (hg : ∀ e, 0 ≤ g e)
    (x xs : N.Flow) (hx : x ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let c : N.Flow → N.Flow := fun z ip => ∑ e ∈ Finset.univ.filter (uses ip),
      (α e * (1 + β e * (load z e / γ e) ^ 4) + θ e)
    N.IsWardrop c xs →
    let gap : ℝ := ∑ ip, c x ip * x ip -
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    κ * |∑ e, g e * load x e - ∑ e, g e * load xs e| ^ 5 ≤ (∑ e, g e) ^ 5 * gap := by sorry

end CarbonPricingTraffic
