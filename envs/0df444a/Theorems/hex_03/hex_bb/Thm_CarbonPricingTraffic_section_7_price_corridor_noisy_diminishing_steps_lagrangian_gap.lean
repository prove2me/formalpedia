-- Prove2me | Theorems.hex_03.hex_bb.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_diminishing_steps_lagrangian_gap
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_diminishing_steps_lagrangian_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:03:06.952922+00:00
-- url     : https://prove2.me/theorems/03bb7b4e-0cb7-5586-9a39-e7d02f22f924
-- title:
--   Price corridor, noisy measurements, diminishing steps: Lagrangian gap $O(\log n/\sqrt n)$
-- statement:
--   This result gives an explicit, horizon-free rate for the Lagrangian gap of corridor-clamped trial-and-error pricing (Section 7) when the regulator only observes noisy emission measurements and uses the diminishing steps $\alpha_k=c/\sqrt{k+1}$. If the observed excesses are bounded and the step-weighted measurement errors have bounded total $S$, then the step-weighted average flow is $O(\log n/\sqrt n)$-optimal for the Lagrangian at the corridor equilibrium price.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows, and let $\tau$ be $\mu$-strongly monotone on $F$ ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Write $C=\sum_j\|g_j\|^2$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Let $c>0$ with $cC\le2\mu$. In round $k$ the regulator observes an emission vector $o^k\in\mathbb R^J$ (a noisy measurement of $G(x(\lambda^k))$) and runs the corridor-clamped update from any $\lambda^0$ in the corridor,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\Bigl\{\underline\lambda_j,\ \lambda^k_j+\frac{c}{\sqrt{k+1}}\bigl(o^k_j-B_j\bigr)\Bigr\}\Bigr\}.$$
--   Assume the observed excesses are bounded, $\|o^k-B\|^2\le M$ for all $k$, and the measurement errors satisfy, for every $n$,
--   $$\sum_{k=0}^{n-1}\frac{c}{\sqrt{k+1}}\,\bigl\|o^k-G(x(\lambda^k))\bigr\|\ \le\ S .$$
--   Write $\mathcal L(y)=\Phi(y)+\sum_j\lambda^*_j(G_j(y)-G_j(x^*))$ for the Lagrangian at the equilibrium price, normalized so that $\mathcal L(x^*)=\Phi(x^*)$. For $n\ge1$ let $A_n=\sum_{k=0}^{n-1}\alpha_k$ and $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$. Then, with $r=\|\lambda^0-\lambda^*\|$,
--   $$\mathcal L(\bar x^n)-\Phi(x^*)\ \le\ \frac{r^2+c^2M\,(1+\log n)+2\,(r+S)\,S}{2c\sqrt n}.$$
--
--   This is the robust counterpart of the corridor diminishing-step Lagrangian rate: with exact measurements ($S=0$) it recovers that rate, and noise only adds the constant $2(r+S)S$ to the numerator. The guarantee holds at every round without knowing the horizon.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares (and `Real.sqrt` of a sum of squares for $r$ and the noise). Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The observations are an arbitrary sequence `obs`. The step-weighted average is written coordinatewise with weights `c / Real.sqrt ((k : ℝ) + 1)`, and $\log$ is the natural logarithm `Real.log`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing from noisy emission observations `obs` with diminishing steps `α_k = c / √(k+1)`, `c C ≤ 2μ`, observed excesses `‖obs_k − B‖² ≤ M`, and step-weighted observation errors `Σ_{k<n} α_k ‖obs_k − G(x(λᵏ))‖ ≤ S`: for every `n ≥ 1`, with `r = ‖λ⁰ − λ*‖`, the step-weighted average flow satisfies `L(x̄ⁿ) − Φ(x*) ≤ (r² + c² M (1 + log n) + 2 (r + S) S) / (2 c √n)` for `L = Φ + ⟨λ*, G − G(x*)⟩` at a corridor equilibrium (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_diminishing_steps_lagrangian_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (c : ℝ) (hc : 0 < c) (hcC : c * (∑ j, ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * (obs k j - B j))))
    (M : ℝ) (hM : ∀ k, ∑ j, (obs k j - B j) ^ 2 ≤ M)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
          Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar ≤
        (∑ j, (lam 0 j - ls j) ^ 2 + c ^ 2 * M * (1 + Real.log n) +
          2 * (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) * S) / (2 * c * Real.sqrt n) := by sorry

end CarbonPricingTraffic
