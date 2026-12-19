-- Prove2me | Theorems.hex_00.hex_be.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_implementation_error
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_implementation_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:48:44.510722+00:00
-- url     : https://prove2.me/theorems/00be6e20-540a-5906-85f2-564d9048ba36
-- title:
--   Corridor pricing with implementation errors: ‖λ_{k+1} − λ*‖_w ≤ q ‖λ_k − λ*‖_w + ‖δ_k‖_w
-- statement:
--   **Corridor pricing with implementation errors: the implemented prices deviate from the computed update by at most $\delta_{k,j}$, and the distance to the corridor equilibrium obeys an explicit error bound.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Fix a target corridor $[\ell_j,h_j]$ with $0\le\ell_j$, and let $\lambda^*$ be a corridor equilibrium for it, with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator computes the update of corridor pricing with step $\alpha>0$, but the price it actually implements may deviate from it, for example because prices are rounded to a tick size or adjusted for administrative reasons. Starting from $\lambda^0\ge0$, the implemented prices satisfy $\lambda^{k+1}\ge0$ and
--   $$\Bigl|\lambda^{k+1}_j-\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}\Bigr|\le\delta_{k,j}\qquad\text{for all }k,j .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and $D_k=\|\delta_k\|_w=\bigl(\sum_j\delta_{k,j}^2/w_j\bigr)^{1/2}$. Then:
--
--   1. (one-step bound) for every $k$, $\|\lambda^{k+1}-\lambda^*\|_w\le q\,\|\lambda^k-\lambda^*\|_w+D_k$;
--   2. (error bound) for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le q^n\,\|\lambda^0-\lambda^*\|_w+\sum_{i=0}^{n-1}q^{\,n-1-i}D_i ;$$
--   3. (uniform deviations) if $\kappa>0$ and $D_k\le\bar D$ for all $k$, then for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le q^n\,\|\lambda^0-\lambda^*\|_w+\frac{\bar D}{1-q}.$$
--
--   With a fixed tick size the prices therefore enter, at a linear rate, a neighbourhood of the equilibrium of radius proportional to the tick size, $\bar D/(1-q)$; implementation errors do not accumulate.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares. Nonnegativity of the implemented prices is a hypothesis, since the equilibrium map $x(\cdot)$ is only assumed for nonnegative prices.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Weighted corridor pricing whose implemented prices λ_{k+1} ≥ 0 deviate from the computed clamped update by at most δ_kj, under the hypotheses of the weighted corridor linear rate, with q = √(1 − α κ) and D_k = √(Σ_j δ_kj² / w_j): ‖λ_{k+1} − λ*‖_w ≤ q ‖λ_k − λ*‖_w + D_k; ‖λ_n − λ*‖_w ≤ q^n ‖λ_0 − λ*‖_w + Σ_{i<n} q^(n−1−i) D_i; and if κ > 0 and D_k ≤ D̄ for all k, then ‖λ_n − λ*‖_w ≤ q^n ‖λ_0 − λ*‖_w + D̄ / (1 − q). -/
theorem section_7_price_corridor_separate_steps_implementation_error (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (δ : ℕ → J → ℝ) (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hpos : ∀ k j, 0 ≤ lam (k + 1) j)
    (himpl : ∀ k j, |lam (k + 1) j -
      min (hi j) (max (lo j) (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))| ≤ δ k j) :
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2 / w j) ≤
        Real.sqrt (1 - α * κ) * Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) + Real.sqrt (∑ j, δ k j ^ 2 / w j)) ∧
    (∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ (n - 1 - i) * Real.sqrt (∑ j, δ i j ^ 2 / w j)) ∧
    (0 < κ → ∀ Dbar : ℝ, (∀ k, Real.sqrt (∑ j, δ k j ^ 2 / w j) ≤ Dbar) →
      ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
        Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          Dbar / (1 - Real.sqrt (1 - α * κ))) := by sorry

end CarbonPricingTraffic
