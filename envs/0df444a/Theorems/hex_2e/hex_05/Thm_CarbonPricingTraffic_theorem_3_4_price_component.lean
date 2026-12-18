-- Prove2me | Theorems.hex_2e.hex_05.Thm_CarbonPricingTraffic_theorem_3_4_price_component
-- name    : CarbonPricingTraffic.theorem_3_4_price_component
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:11:48.328782+00:00
-- url     : https://prove2.me/theorems/2e05f3e9-293f-58fc-9901-3b9f87e42a54
-- title:
--   Theorem 3.4 (proof): optimality of the price component gives (5)
-- statement:
--   Let $M_j\ge0$ for $j\in J$, let $\Lambda=\prod_{j\in J}[0,M_j]$, and let $v\in\mathbb R^J$ (in the application, $v_j=G_j(x^*)-B'_j$). If $\lambda^*\in\Lambda$ maximizes $\mu\mapsto\langle\mu,v\rangle=\sum_j\mu_jv_j$ over $\Lambda$, then
--
--   1. $\lambda^*_j\,v_j\ge0$ for every $j$ (inequality (5));
--   2. $\lambda^*_j=M_j$ for every $j$ with $v_j>0$.
--
--   This is the consequence of the optimality of the second component of the fixed point $(x^*,\lambda^*)\in\Gamma(x^*,\lambda^*)$ in the proof of Theorem 3.4. It feeds into the budget argument that shows $G_j(x^*)\le B'_j$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.4, eq. (5), p. 15

import Mathlib

namespace CarbonPricingTraffic

/-- **Optimality of the price component in the proof of Theorem 3.4** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 15: "the optimality of
the second component implies `λ*_j (G_j(x*) - B'_j) ≥ 0` (5) for all `j`, and `λ*_j = M_j` holds if
`G_j(x*) > B'_j`"). Let `Λ = ∏_j [0, M_j]` and let `λ* ∈ Λ` maximize `μ ↦ ⟨μ, v⟩` over `Λ`, where
`v_j = G_j(x*) - B'_j`. Then `λ*_j v_j ≥ 0` for every `j`, and `λ*_j = M_j` whenever `v_j > 0`. -/
theorem theorem_3_4_price_component {J : Type} [Fintype J] [DecidableEq J] (M v lam : J → ℝ)
    (hM : ∀ j, 0 ≤ M j) (hlam : ∀ j, 0 ≤ lam j ∧ lam j ≤ M j)
    (hmax : ∀ μ : J → ℝ, (∀ j, 0 ≤ μ j ∧ μ j ≤ M j) → ∑ j, μ j * v j ≤ ∑ j, lam j * v j) :
    (∀ j, 0 ≤ lam j * v j) ∧ ∀ j, 0 < v j → lam j = M j := by sorry

end CarbonPricingTraffic
