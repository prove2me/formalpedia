-- Prove2me | Theorems.hex_19.hex_ab.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_time_varying_delay
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_time_varying_delay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:08:19.531411+00:00
-- url     : https://prove2.me/theorems/19abce28-1dd0-5f10-8e53-0218b86fbb0a
-- title:
--   Multi-pollutant pricing with time-varying measurement delays d_k ≤ d converges at the rate of the worst-case delay d
-- statement:
--   **Multi-pollutant trial-and-error pricing with irregular, time-varying measurement delays $d_k\le d$ converges at the same linear rate as with the constant worst-case delay $d$.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator learns emissions with a delay that may vary from period to period: in period $k$ it uses the emissions observed $d_k$ periods earlier, where $0\le d_k\le d$ for a fixed bound $d$. Starting from $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^{k-d_k}))-B_j\bigr)\bigr\},\qquad\alpha>0 ,$$
--   with the convention $\lambda^{i}=\lambda^0$ for $i<0$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and $\beta=\alpha C_w/\mu$. Then:
--
--   1. for every $\rho\in(0,1]$ with $(q+\beta)\rho^d+\beta\le\rho^{d+1}$ and every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le\rho^n\,\|\lambda^0-\lambda^*\|_w ;$$
--   2. if $q+2\beta<1$, then such a $\rho$ exists with $\rho<1$, and $\|\lambda^n-\lambda^*\|_w\to0$.
--
--   Reporting delays in practice need not be constant. The result shows that only the worst-case delay $d$ matters: any delay pattern bounded by $d$ converges at least as fast as the constant delay $d$, and the convergence condition $q+2\beta<1$ does not depend on the delays at all.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The delayed index is the natural-number subtraction `k - dk k`, so delays reaching before the start use the emissions at $\lambda^0$. The quantities $q$ and $\beta$ are passed as parameters together with their defining equations.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Pricing λ_{k+1,j} = max(0, λ_kj + α w_j (G_j(x(λ_{k−d_k})) − B_j)) with delays d_k ≤ d, under the hypotheses of the weighted linear rate, q = √(1 − α κ), β = α C_w / μ: for every ρ ∈ (0, 1] with (q + β) ρ^d + β ≤ ρ^(d+1), ‖λ_n − λ*‖_w ≤ ρ^n ‖λ_0 − λ*‖_w; if q + 2β < 1 such a ρ < 1 exists and ‖λ_n − λ*‖_w → 0. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_time_varying_delay (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (d : ℕ) (dk : ℕ → ℕ) (hdk : ∀ k, dk k ≤ d)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam (k - dk k))) - B j)))
    (q β : ℝ) (hq : q = Real.sqrt (1 - α * κ))
    (hβ : β = α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) :
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1) →
      ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
        ρ ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j)) ∧
    (q + 2 * β < 1 → (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1)) ∧
      Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0)) := by sorry

end CarbonPricingTraffic
