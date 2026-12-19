-- Prove2me | Theorems.hex_35.hex_39.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_variable_scale_summable
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_variable_scale_summable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:19:33.543103+00:00
-- url     : https://prove2.me/theorems/3539fc3f-fe0e-50a6-91bb-3a9a87f55676
-- title:
--   Price corridor, noisy pricing with separate step weights and variable scale: summability of the step-weighted flow error
-- statement:
--   This result shows that corridor-clamped trial-and-error pricing (Section 7) with a separate step weight for each credit market and a variable common step scale still makes the step-weighted squared flow error summable when emissions are measured with errors, provided the step-weighted observation errors are summable.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Fix weights $w_j>0$ and scales $\eta_k>0$ with $\eta_k\sum_jw_j\|g_j\|^2\le\mu$. In round $k$ the regulator observes emission levels $o^k\in\mathbb R^J$ instead of $G(x(\lambda^k))$, and updates from any $\lambda^0\ge0$
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\bigl\{\underline\lambda_j,\ \lambda^k_j+\eta_kw_j\,(o^k_j-B_j)\bigr\}\Bigr\}.$$
--   Write $\|v\|_{w}=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$, and define the weighted observation error
--   $$\nu_k=\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}.$$
--   Assume that $\sum_{k<n}\eta_k\nu_k\le S$ for every $n$. Then, for every $n$,
--   $$\mu\sum_{k<n}\eta_k\,\|x(\lambda^k)-x^*\|^2\ \le\ \bigl(\|\lambda^0-\lambda^*\|_{w}+S\bigr)^2+2S^2 .$$
--
--   So $\sum_k\eta_k\|x(\lambda^k)-x^*\|^2<\infty$, and if $\sum_k\eta_k=\infty$ the flow error becomes arbitrarily small along a subsequence. With $w\equiv1$ this is the noisy variable-step corridor summability estimate, and with exact measurements ($S=0$) it is the weighted variable-scale corridor estimate with bound $\|\lambda^0-\lambda^*\|_w^2$.
--
--   **Formalization Note.** The step for pollutant $j$ in round $k$ is `α k * w j`. Norms are written as square roots of weighted sums of squares, and $\|x\|$ for flows is Euclidean. Emissions are `Inst.totalExt (Inst.constExt g) j`. The observations are an arbitrary sequence `obs`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing with step weights `w_j > 0`, a variable scale `α_k > 0` with `α_k ∑_j w_j ‖g_j‖² ≤ μ`, and noisy observations `obs`: if `∑_{k<n} α_k ν_k ≤ S` for all `n`, where `ν_k = (∑_j w_j (obs_kj − G_j(x(λᵏ)))²)^{1/2}`, then `μ ∑_{k<n} α_k ‖x(λᵏ) − x*‖² ≤ (‖λ⁰ − λ*‖_w + S)² + 2 S²` with `‖v‖_w² = ∑_j v_j² / w_j`, at a corridor equilibrium `(λ*, x*)` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_separate_steps_variable_scale_summable (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j))))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n, μ * ∑ k ∈ Finset.range n, α k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) ^ 2 + 2 * S ^ 2 := by sorry

end CarbonPricingTraffic
