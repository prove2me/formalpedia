-- Prove2me | Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
-- name    : CarbonPricingTraffic.lemma_4_1_monotone_costs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:39.196818+00:00
-- url     : https://prove2.me/theorems/39267146-5dc5-5c5c-9013-d010b2374004
-- title:
--   Monotonicity of externality in the price for monotone travel times
-- statement:
--   Let the travel times $\tau$ be **monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),\,x-y\rangle\ \ge\ 0\qquad\text{for all }x,y\in F,$$
--   without assuming a potential. Let the externalities be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$, with total externalities $G_j(x)=\sum_{(i,p)}g^0_{i,p,j}x_{i,p}$. Let $\lambda^1,\lambda^2\in\mathbb R^J$ be price vectors and let $x_1\in\mathrm{WE}(\lambda^1)$, $x_2\in\mathrm{WE}(\lambda^2)$. Then
--
--   $$\sum_{j\in J}(\lambda^2_j-\lambda^1_j)\big(G_j(x_2)-G_j(x_1)\big)+\langle\tau(x_2)-\tau(x_1),\,x_2-x_1\rangle\ \le\ 0 .$$
--
--   In particular:
--
--   1. $\sum_j(\lambda^2_j-\lambda^1_j)\big(G_j(x_2)-G_j(x_1)\big)\le0$;
--   2. if $\lambda^1$ and $\lambda^2$ differ only in class $j$ and $\lambda^1_j<\lambda^2_j$, then $G_j(x_2)\le G_j(x_1)$.
--
--   For a single class this is the monotonicity of total externality in the price (Lemma 4.1), now for every monotone travel time function, including asymmetric ones without a potential. The first inequality also quantifies the decrease: a strictly monotone $\tau$ forces a strict decrease whenever the equilibrium flow changes.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and Remark 4.1, p. 25 (generalized from convex potentials to monotone travel times); variational inequality (VI) and Lemma 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Lemma 4.1 for monotone travel times** (generalization of Lemma 4.1, p. 25, and of its
multi-class form, of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2: the potential `Φ` is replaced by monotonicity of `τ`, using the variational
inequality of Lemma 3.1, p. 10). Let `τ` be monotone on `F`
(`⟨τ(x) − τ(y), x − y⟩ ≥ 0`), let the externalities be constant, `g_j ≡ g0_j`, and let
`x₁ ∈ WE(λ¹)`, `x₂ ∈ WE(λ²)` for arbitrary price vectors `λ¹, λ²`. Then
`∑_j (λ²_j − λ¹_j)(G_j(x₂) − G_j(x₁)) + ⟨τ(x₂) − τ(x₁), x₂ − x₁⟩ ≤ 0`; in particular
`∑_j (λ²_j − λ¹_j)(G_j(x₂) − G_j(x₁)) ≤ 0`, and if `λ¹` and `λ²` differ only in class `j` with
`λ¹_j < λ²_j`, then `G_j(x₂) ≤ G_j(x₁)`. -/
theorem lemma_4_1_monotone_costs (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂) :
    ∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
        Inst.totalExt (Inst.constExt g0) j x₁) +
      ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ≤ 0 ∧
    ∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
        Inst.totalExt (Inst.constExt g0) j x₁) ≤ 0 ∧
    ∀ j, (∀ k, k ≠ j → l₁ k = l₂ k) → l₁ j < l₂ j →
      Inst.totalExt (Inst.constExt g0) j x₂ ≤ Inst.totalExt (Inst.constExt g0) j x₁ := by sorry

end CarbonPricingTraffic
