-- Prove2me | Theorems.hex_11.hex_70.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_price_volatility
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_price_volatility
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:21:25.139484+00:00
-- url     : https://prove2.me/theorems/117095da-6e1d-5c35-9aa8-3998e34a6d64
-- title:
--   Corridor price volatility: ‖λ_{k+1} − λ_k‖_w ≤ (1 + q) q^k ‖λ_0 − λ*‖_w and finite total price movement
-- statement:
--   **Corridor pricing has geometrically decaying price changes and finite total price movement.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Fix a target corridor $[\ell_j,h_j]$ with $0\le\ell_j$, and let $\lambda^*$ be a corridor equilibrium for it, with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   Starting from $\lambda^0\ge0$, the regulator runs
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$. Then:
--
--   1. (price changes) for every $k$,
--   $$\|\lambda^{k+1}-\lambda^k\|_w\le(1+q)\,q^k\,\|\lambda^0-\lambda^*\|_w ;$$
--   2. (total price movement) if $\kappa>0$, then for every $n$,
--   $$\sum_{k=0}^{n-1}\|\lambda^{k+1}-\lambda^k\|_w\le\frac{1+q}{1-q}\,\|\lambda^0-\lambda^*\|_w .$$
--
--   Price stability matters to the regulated parties as much as convergence does. The result shows that the period-to-period price changes decay geometrically and that the total distance travelled by the price path is finite, bounded by a multiple of the initial error. In particular the scheme does not oscillate: its cumulative adjustments are bounded independently of the horizon.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted corridor linear rate, with q = √(1 − α κ): ‖λ_{k+1} − λ_k‖_w ≤ (1 + q) q^k ‖λ_0 − λ*‖_w for every k, and if κ > 0 then Σ_{k<n} ‖λ_{k+1} − λ_k‖_w ≤ (1 + q)/(1 − q) ‖λ_0 − λ*‖_w for every n, where λ* is a corridor equilibrium. -/
theorem section_7_price_corridor_separate_steps_price_volatility (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) ≤
      (1 + Real.sqrt (1 - α * κ)) * Real.sqrt (1 - α * κ) ^ k * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j)) ∧
    (0 < κ → ∀ n, ∑ k ∈ Finset.range n, Real.sqrt (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) ≤
      (1 + Real.sqrt (1 - α * κ)) / (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j)) := by sorry

end CarbonPricingTraffic
