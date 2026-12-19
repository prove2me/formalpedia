-- Prove2me | Theorems.hex_3b.hex_87.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_diminishing_steps_flow_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_diminishing_steps_flow_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:44:42.493777+00:00
-- url     : https://prove2.me/theorems/3b87e24b-1412-5b1f-956b-1b61cb56ba04
-- title:
--   Corridor pricing, noisy measurements, diminishing steps: average and best-iterate flows within $O(1/\sqrt n)$
-- statement:
--   This result gives explicit, horizon-free rates for the equilibrium flows of corridor-clamped trial-and-error pricing (Section 7) when the regulator only observes noisy emission measurements and uses the diminishing steps $\alpha_k=c/\sqrt{k+1}$. If the step-weighted measurement errors have bounded total $S$, then both the step-weighted average flow and the best flow among the first $n$ rounds are within squared distance $O(1/\sqrt n)$ of the corridor equilibrium flow.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Let $c>0$ with $cC\le\mu$. In round $k$ the regulator observes an emission vector $o^k\in\mathbb R^J$ (a noisy measurement of $G(x(\lambda^k))$) and runs the corridor-clamped update from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\Bigl\{\underline\lambda_j,\ \lambda^k_j+\frac{c}{\sqrt{k+1}}\bigl(o^k_j-B_j\bigr)\Bigr\}\Bigr\},$$
--   Assume the measurement errors satisfy, for every $n$,
--   $$\sum_{k=0}^{n-1}\frac{c}{\sqrt{k+1}}\,\bigl\|o^k-G(x(\lambda^k))\bigr\|\ \le\ S .$$
--   For $n\ge1$ let $A_n=\sum_{k=0}^{n-1}\alpha_k$ and $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$, and put $R=(\|\lambda^0-\lambda^*\|+S)^2+2S^2$. Then:
--
--   1. the averaged flow satisfies
--   $$\|\bar x^n-x^*\|^2\ \le\ \frac{R}{\mu c\sqrt n};$$
--   2. some round $k<n$ satisfies
--   $$\|x(\lambda^k)-x^*\|^2\ \le\ \frac{R}{\mu c\sqrt n}.$$
--
--   This is the robust counterpart of the diminishing-step flow rate: with exact measurements ($S=0$) it recovers that rate, and noisy measurements only enlarge the constant. The guarantee holds at every round without knowing the horizon.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares (and `Real.sqrt` of a sum of squares for the noise). Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The observations are an arbitrary sequence `obs`. The step-weighted average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing from noisy emission observations `obs` with diminishing steps `α_k = c / √(k+1)`, `c C ≤ μ`, and step-weighted observation errors `Σ_{k<n} α_k ‖obs_k − G(x(λᵏ))‖ ≤ S`: for every `n ≥ 1`, with `R = (‖λ⁰ − λ*‖ + S)² + 2 S²`, the step-weighted average flow satisfies `‖x̄ⁿ − x*‖² ≤ R / (μ c √n)`, and some round `k < n` satisfies `‖x(λᵏ) − x*‖² ≤ R / (μ c √n)` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_diminishing_steps_flow_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (c : ℝ) (hc : 0 < c) (hcC : c * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * (obs k j - B j))))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      ∑ ip, (xbar ip - xstar ip) ^ 2 ≤
        ((Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2) / (μ * c * Real.sqrt n) ∧
      ∃ k < n, ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
        ((Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2) / (μ * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
