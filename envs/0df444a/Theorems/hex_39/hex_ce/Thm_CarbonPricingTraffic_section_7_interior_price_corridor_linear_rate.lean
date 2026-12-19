-- Prove2me | Theorems.hex_39.hex_ce.Thm_CarbonPricingTraffic_section_7_interior_price_corridor_linear_rate
-- name    : CarbonPricingTraffic.section_7_interior_price_corridor_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:30:07.601754+00:00
-- url     : https://prove2.me/theorems/39ceee99-16e0-5c2d-bda3-f1766540b23a
-- title:
--   Linear convergence of price-corridor pricing from network data (interior equilibria, identifiable emissions)
-- statement:
--   **Linear convergence of price-corridor pricing from network data: interior equilibria and identifiable emission factors.**
--
--   Consider a traffic network with a latency map $\tau$ that is, on the feasible flows, $\mu$-strongly monotone ($\mu>0$) and $L_\tau$-Lipschitz ($L_\tau>0$), and $J$ pollutants with constant emission factors $g_j$, totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$ and caps $B_j$. Assume:
--
--   1. **identifiability:** for some $\gamma\ge0$, $\gamma\|v\|\le\bigl\|\sum_jv_jg_j-\theta\bigr\|$ for every $v\in\mathbb R^J$ and every vector $\theta$ that is constant on the paths of each commodity;
--   2. **interiority:** the Wardrop equilibrium $x(\lambda)$ at every nonnegative price vector $\lambda$ uses every path, and so does $x^*$;
--   3. each pollutant has a price corridor $[\ell_j,h_j]$ with $0\le\ell_j$, and $(\lambda^*,x^*)$ is a corridor equilibrium: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Set $\kappa=\mu\gamma^2/L_\tau^2$ and choose $\alpha>0$ with $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$, where $C=\sum_j\|g_j\|^2$. Run the corridor update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}$$
--   from $\lambda^0\ge0$. Then for every $n$,
--   $$\|\lambda^n-\lambda^*\|^2\le\Bigl(1-\frac{\alpha\mu\gamma^2}{L_\tau^2}\Bigr)^n\|\lambda^0-\lambda^*\|^2 .$$
--
--   In contrast to the abstract corridor linear-rate theorem, every constant here is computable from the network data: the monotonicity and Lipschitz constants of the latencies and the identifiability constant of the emission factors.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Norms are Euclidean norms.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- If τ is μ-strongly monotone and L_τ-Lipschitz (L_τ > 0), the emission factors are γ-identifiable and all relevant Wardrop equilibria are interior, then with κ = μγ²/L_τ², ακ ≤ 1 and αC² ≤ κμ², the corridor update λ_{k+1} = min(h, max(ℓ, λ_k + α(G(x(λ_k)) − B))) satisfies ‖λ_n − λ*‖² ≤ (1 − ακ)ⁿ ‖λ_0 − λ*‖². -/
theorem section_7_interior_price_corridor_linear_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 < Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g : J → N.Path → ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hid : ∀ (v : J → ℝ) (θ : N.I → ℝ),
      γ * Real.sqrt (∑ j, v j ^ 2) ≤ Real.sqrt (∑ ip, (∑ j, v j * g j ip - θ ip.1) ^ 2))
    (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (hxspos : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → ∀ ip, 0 < xs l ip)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls) (hxstarpos : ∀ ip, 0 < xstar ip)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (α : ℝ) (hα : 0 < α) (hακ : α * (μ * γ ^ 2 / Lτ ^ 2) ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ μ * γ ^ 2 / Lτ ^ 2 * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤
      (1 - α * (μ * γ ^ 2 / Lτ ^ 2)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 := by sorry

end CarbonPricingTraffic
