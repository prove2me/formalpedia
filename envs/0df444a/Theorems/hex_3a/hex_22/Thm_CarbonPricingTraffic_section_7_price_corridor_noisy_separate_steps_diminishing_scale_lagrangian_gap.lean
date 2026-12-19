-- Prove2me | Theorems.hex_3a.hex_22.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_diminishing_scale_lagrangian_gap
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_diminishing_scale_lagrangian_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:53:14.561809+00:00
-- url     : https://prove2.me/theorems/3a223678-2894-5640-975a-ca2195cb409c
-- title:
--   Price corridor, noisy measurements, weighted diminishing steps: Lagrangian gap $O(\log n/\sqrt n)$
-- statement:
--   This result gives an explicit, horizon-free rate for the Lagrangian gap of trial-and-error pricing with a price corridor (Section 7), pollutant-specific step weights $w_j$ and the diminishing scale $\alpha_k=c/\sqrt{k+1}$, when the regulator only observes noisy emission measurements. If the observed excesses are bounded and the step-weighted measurement errors have bounded total $S$, then the step-weighted average flow is $O(\log n/\sqrt n)$-optimal for the Lagrangian at the corridor equilibrium price.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows, and let $\tau$ be $\mu$-strongly monotone on $F$ ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Let $c>0$ with $cC_w\le\mu$. In round $k$ the regulator observes an emission vector $o^k\in\mathbb R^J$ (a noisy measurement of $G(x(\lambda^k))$) and runs the corridor-clamped update from any $\lambda^0$ in the corridor,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\Bigl\{\underline\lambda_j,\ \lambda^k_j+\frac{c\,w_j}{\sqrt{k+1}}\bigl(o^k_j-B_j\bigr)\Bigr\}\Bigr\}.$$
--   Assume the observed excesses are bounded, $\sum_jw_j(o^k_j-B_j)^2\le M$ for all $k$, and the weighted measurement errors $\nu_k=\bigl(\sum_jw_j(o^k_j-G_j(x(\lambda^k)))^2\bigr)^{1/2}$ satisfy, for every $n$,
--   $$\sum_{k=0}^{n-1}\frac{c}{\sqrt{k+1}}\,\nu_k\ \le\ S .$$
--   Write $\mathcal L(y)=\Phi(y)+\sum_j\lambda^*_j(G_j(y)-G_j(x^*))$ for the Lagrangian at the equilibrium price, normalized so that $\mathcal L(x^*)=\Phi(x^*)$. For $n\ge1$ let $A_n=\sum_{k=0}^{n-1}\alpha_k$ and $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$. Then, with $r=\|\lambda^0-\lambda^*\|_w$,
--   $$\mathcal L(\bar x^n)-\Phi(x^*)\ \le\ \frac{r^2+c^2M\,(1+\log n)+2\,(r+S)\,S}{2c\sqrt n}.$$
--
--   This is the corridor counterpart of the weighted noisy diminishing-scale Lagrangian rate for the projected update; the step condition is $cC_w\le\mu$ instead of $2\mu$. Noise only adds the constant $2(r+S)S$ to the numerator. The guarantee holds at every round without knowing the horizon.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares (weighted for prices and observations, with `Real.sqrt` for $r$ and the noise). Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The observations are an arbitrary sequence `obs`. The step for pollutant $j$ is `c / Real.sqrt ((k : ℝ) + 1) * w j`. The step-weighted average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`, and $\log$ is the natural logarithm `Real.log`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing from noisy observations `obs` with steps `c / √(k+1) · w_j`, `c ∑_j w_j ‖g_j‖² ≤ μ`, observed excesses `∑_j w_j (obs_kj − B_j)² ≤ M`, and weighted observation errors `∑_{k<n} c/√(k+1) · ν_k ≤ S`: for every `n ≥ 1`, with `r = ‖λ⁰ − λ*‖_w`, the scale-weighted average flow satisfies `L(x̄ⁿ) − Φ(x*) ≤ (r² + c² M (1 + log n) + 2 (r + S) S) / (2 c √n)` for the Lagrangian `L = Φ + ⟨λ*, G − G(x*)⟩` at a corridor equilibrium (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_separate_steps_diminishing_scale_lagrangian_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (c : ℝ) (hc : 0 < c) (hcC : c * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j * (obs k j - B j))))
    (M : ℝ) (hM : ∀ k, ∑ j, w j * (obs k j - B j) ^ 2 ≤ M)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
          Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar ≤
        (∑ j, (lam 0 j - ls j) ^ 2 / w j + c ^ 2 * M * (1 + Real.log n) +
          2 * (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) * S) / (2 * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
