-- Prove2me | Theorems.hex_45.hex_23.Thm_CarbonPricingTraffic_theorem_3_3_price_bound
-- name    : CarbonPricingTraffic.theorem_3_3_price_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:52:11.652028+00:00
-- url     : https://prove2.me/theorems/45235635-c654-5522-9df1-0423a0760e3a
-- title:
--   Theorem 3.3 (proof): the price bound (4) and implementability of $B'$
-- statement:
--   Let $J$ be a finite set of externality classes. For $j\in J$ let $\lambda^*_j\ge0$ be prices, $\alpha_j>0$ and $\beta_j\le1$ smoothness parameters, $B_j$ budgets, and $B'_j$ the scaled budgets defined by $(1-\beta_j)B'_j=\alpha_jB_j$. Let $G_j=G_j(x^*)$ and $G_j(y)$ be the externalities of the flows $x^*$ and $y$, with $\delta_j:=B_j-G_j(y)>0$. Assume the complementarity inequalities (5),
--
--   $$
--   \lambda^*_j\,(G_j-B'_j)\ge0\qquad(j\in J),
--   $$
--
--   and the bound
--
--   $$
--   D\ \ge\ \sum_{j\in J}\lambda^*_j\bigl((1-\beta_j)G_j-\alpha_jG_j(y)\bigr).
--   $$
--
--   Then:
--
--   1. The right-hand side equals $\displaystyle\sum_{j}\lambda^*_j(1-\beta_j)(G_j-B'_j)+\sum_j\lambda^*_j\alpha_j\bigl(B_j-G_j(y)\bigr)$.
--   2. For every $j$, $\displaystyle\lambda^*_j\le\frac{D}{\alpha_j\delta_j}$; this is the price bound (4).
--   3. If $M_j>D/(\alpha_j\delta_j)$ for all $j$, and $\lambda^*_j=M_j$ whenever $G_j>B'_j$, then $G_j\le B'_j$ for every $j$. That is, $x^*$ respects the scaled budget $B'$.
--
--   This is the concluding computation in the proof of Theorem 3.3. After Kakutani's theorem has produced the fixed point $(x^*,\lambda^*)$, it turns the variational and complementarity inequalities into the explicit price bound (4) and into implementability of $B'$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.3, p. 15, eqs. (4)-(5) and the final paragraph

import Mathlib

namespace CarbonPricingTraffic

/-- **Price bound (4), final step of the proof of Theorem 3.3** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 15). Let `λ*` be prices,
`G = G(x*)`, `Gy = G(y)`, and `B' ` the scaled budget with `(1 - β_j) B'_j = α_j B_j`. If the
complementarity inequalities (5) `λ*_j (G_j - B'_j) ≥ 0` hold and
`D ≥ ∑_j λ*_j ((1 - β_j) G_j - α_j Gy_j)`, then `λ*_j ≤ D / (α_j δ_j)` with
`δ_j = B_j - Gy_j > 0`; if moreover `λ*_j = M_j` whenever `G_j > B'_j` and
`M_j > D / (α_j δ_j)`, then `G_j ≤ B'_j` for every `j`. -/
theorem theorem_3_3_price_bound {J : Type} [Fintype J] (lam α β B B' G Gy M : J → ℝ) (D : ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hα : ∀ j, 0 < α j) (hβ : ∀ j, β j ≤ 1)
    (hB' : ∀ j, (1 - β j) * B' j = α j * B j) (hδ : ∀ j, Gy j < B j)
    (h5 : ∀ j, 0 ≤ lam j * (G j - B' j))
    (hD : ∑ j, lam j * ((1 - β j) * G j - α j * Gy j) ≤ D) :
    (∑ j, lam j * ((1 - β j) * G j - α j * Gy j) =
        ∑ j, lam j * (1 - β j) * (G j - B' j) + ∑ j, lam j * α j * (B j - Gy j)) ∧
    (∀ j, lam j ≤ D / (α j * (B j - Gy j))) ∧
    ((∀ j, D / (α j * (B j - Gy j)) < M j) → (∀ j, B' j < G j → lam j = M j) →
      ∀ j, G j ≤ B' j) := by sorry

end CarbonPricingTraffic
