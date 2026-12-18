-- Prove2me | Theorems.hex_2f.hex_87.Thm_CarbonPricingTraffic_theorem_4_2_monotone_constant
-- name    : CarbonPricingTraffic.theorem_4_2_monotone_constant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:45:12.020284+00:00
-- url     : https://prove2.me/theorems/2f870676-ca02-50e9-a98d-30f6b66c1a54
-- title:
--   Explicit strictly implementing prices for constant externalities
-- statement:
--   Let the travel times $\tau$ be continuous and monotone on the set $F$ of feasible flows, $\langle\tau(x)-\tau(y),x-y\rangle\ge0$, and let the externalities be constant with nonnegative factors $g^0_{i,p,j}\ge0$. Let $y$ be a feasible flow strictly respecting a budget $B\ge0$ such that
--   $$U=\sum_{j\in J}\frac{G_j(y)}{B_j}<1 ;$$
--   for a single externality class this just means $G(y)<B$. Put $D=\max_{x\in F}\langle\tau(y),y-x\rangle$. Then the explicit prices
--   $$\lambda_j=\frac{D+1}{(1-U)\,B_j}$$
--   are nonnegative, $\mathrm{WE}(\lambda)$ is nonempty, and every $x\in\mathrm{WE}(\lambda)$ respects $B$, i.e. $G_j(x)\le B_j$ for all $j$. In particular $B$ is strictly implementable.
--
--   Constant externalities are $(1,0)$-smooth, so Theorem 4.2 with $\rho=1$ applies with no loss in the budget. For a single class the condition reduces to strict feasibility, and the formula gives an explicit price $\lambda=(D+1)/(B-G(y))$. Computing it needs only one linear optimization over $F$, i.e. one shortest-path computation per commodity.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2 and its proof, p. 24, specialized to constant externalities ((1,0)-smooth) and ρ = 1, for monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Explicit strictly implementing prices for constant externalities and monotone travel times**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Theorem 4.2 and its proof, p. 24, instantiated with constant externalities,
which are `(1, 0)`-smooth, and `ρ = 1`; travel times only need to be continuous and monotone on
`F`, `⟨τ(x) − τ(y), x − y⟩ ≥ 0`). Let the externality factors `g0 ≥ 0` be constant, let `y` be a
feasible flow strictly respecting `B ≥ 0` with `U = ∑_j G_j(y)/B_j < 1` (for a single class this
is just `G(y) < B`), and let `D = max_{x ∈ F} ⟨τ(y), y − x⟩` (written `sSup` of the image of `F`).
Then the explicit prices `λ_j = (D + 1)/((1 − U) B_j)` are nonnegative, `WE(λ)` is nonempty, and
every `x ∈ WE(λ)` respects `B`; in particular `B` is strictly implementable. -/
theorem theorem_4_2_monotone_constant (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip)
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects (Inst.constExt g0) B y)
    (hU : ∑ j, Inst.totalExt (Inst.constExt g0) j y / B j < 1) :
    (∀ j, 0 ≤ (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((1 - ∑ k, Inst.totalExt (Inst.constExt g0) k y / B k) * B j)) ∧
    (N.WE τ (Inst.constExt g0) (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((1 - ∑ k, Inst.totalExt (Inst.constExt g0) k y / B k) * B j))).Nonempty ∧
    (∀ x ∈ N.WE τ (Inst.constExt g0) (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((1 - ∑ k, Inst.totalExt (Inst.constExt g0) k y / B k) * B j)),
      N.Respects (Inst.constExt g0) B x) ∧
    N.StrictlyImplementable τ (Inst.constExt g0) B := by sorry

end CarbonPricingTraffic
