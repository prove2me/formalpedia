-- Prove2me | Theorems.hex_13.hex_7e.Thm_CarbonPricingTraffic_theorem_4_1_kkt_steps
-- name    : CarbonPricingTraffic.theorem_4_1_kkt_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:52:50.121996+00:00
-- url     : https://prove2.me/theorems/137e5159-dda7-5140-9e1f-2aaa5aab0dcf
-- title:
--   Theorem 4.1 (ii), proof: active-set stationarity and complementary slackness
-- statement:
--   Let $P$ be a finite set of paths and $J$ a finite set of externality classes, and write $\langle u,v\rangle=\sum_{p\in P}u_pv_p$.
--
--   1. **Forward direction.** Let $x,x^*\in\mathbb R^P$, $\lambda^*\in\mathbb R^J_{\ge0}$, $\alpha\in\mathbb R^J_{>0}$, and let $J^*\subseteq J$ be the set of active budget constraints, with $\lambda^*_j=0$ for $j\notin J^*$. Suppose the stationarity inequality
--   $$
--   \langle\tau(x^*),x-x^*\rangle\ \ge\ -\sum_{j\in J}\lambda^*_j\,\langle\alpha_j\,g_j(x^*),x-x^*\rangle
--   $$
--   holds, and $\langle g_j(x^*),x-x^*\rangle\le0$ for all $j\in J^*$, as for flows $x$ feasible for the linear program (7). Then the sum equals the sum over $j\in J^*$ only, and $\langle\tau(x^*),x-x^*\rangle\ge0$.
--   2. **Converse direction.** Let $F=\{x\in\mathbb R^P\mid Ax\le b\}$ with $A\in\mathbb R^{m\times P}$, $b\in\mathbb R^m$. If $\mu\in\mathbb R^m_{\ge0}$ satisfies complementary slackness $\mu^\top(b-Ax^*)=0$, then for every $x\in F$
--   $$
--   \langle-\mu^\top A,\ x-x^*\rangle\ \ge\ 0 .
--   $$
--
--   In the proof of Theorem 4.1 (ii), the first step shows that an optimal solution $x^*$ of (P) with KKT multiplier $\lambda^*$ solves the linear program (7). The second step is the inequality $L(\lambda^*,x)\ge L(\lambda^*,x^*)+\langle-\mu^\top A,x-x^*\rangle\ge L(\lambda^*,x^*)$, which turns LP duality for (7) into a KKT multiplier for (P).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.1, Statement (ii), p. 20

import Mathlib

namespace CarbonPricingTraffic

/-- **Two steps in the proof of Theorem 4.1 (ii)** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 20).
1. (forward direction) If `λ*_j = 0` for `j ∉ J*`, the stationarity inequality
   `⟨τ(x*), x - x*⟩ ≥ -∑_j λ*_j ⟨α_j g_j(x*), x - x*⟩` holds, `λ* ≥ 0`, `α > 0` and
   `⟨g_j(x*), x - x*⟩ ≤ 0` for the active classes `j ∈ J*`, then the sum may be restricted to `J*`
   and `⟨τ(x*), x - x*⟩ ≥ 0`.
2. (converse direction) If `F = {x | A x ≤ b}`, `μ ≥ 0` and `μᵀ(b - A x*) = 0`, then
   `⟨-μᵀA, x - x*⟩ ≥ 0` for every `x ∈ F`. -/
theorem theorem_4_1_kkt_steps {P J m : Type} [Fintype P] [Fintype J] [Fintype m]
    [DecidableEq J] :
    (∀ (τx : P → ℝ) (gx : J → P → ℝ) (x xs : P → ℝ) (lam α : J → ℝ) (Js : Finset J),
      (∀ j, 0 ≤ lam j) → (∀ j, 0 < α j) → (∀ j, j ∉ Js → lam j = 0) →
      (∀ j ∈ Js, ∑ p, gx j p * (x p - xs p) ≤ 0) →
      ∑ p, τx p * (x p - xs p) ≥ -∑ j, lam j * ∑ p, α j * gx j p * (x p - xs p) →
      (∑ j, lam j * ∑ p, α j * gx j p * (x p - xs p) =
          ∑ j ∈ Js, lam j * ∑ p, α j * gx j p * (x p - xs p)) ∧
        0 ≤ ∑ p, τx p * (x p - xs p)) ∧
    (∀ (A : Matrix m P ℝ) (b : m → ℝ) (μ : m → ℝ) (x xs : P → ℝ),
      (∀ i, 0 ≤ μ i) → (∀ i, (A.mulVec x) i ≤ b i) → μ ⬝ᵥ (b - A.mulVec xs) = 0 →
      0 ≤ (-(Matrix.vecMul μ A)) ⬝ᵥ (x - xs)) := by sorry

end CarbonPricingTraffic
