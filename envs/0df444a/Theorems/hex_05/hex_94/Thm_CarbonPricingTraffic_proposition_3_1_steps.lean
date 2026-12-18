-- Prove2me | Theorems.hex_05.hex_94.Thm_CarbonPricingTraffic_proposition_3_1_steps
-- name    : CarbonPricingTraffic.proposition_3_1_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:07.734626+00:00
-- url     : https://prove2.me/theorems/05941829-5f6c-5681-b6c7-19519c776f23
-- title:
--   Proposition 3.1 (proof): with $g=\tau$ equilibria are price-independent; the limit $\delta\to0$
-- statement:
--   Let $N$ be a network instance with feasible flows $\mathcal F$ and continuous travel times $\tau$, and augment it with a single externality class $|J|=1$ whose externality function is $g:=\tau$.
--
--   1. For every price $\lambda\ge0$, the perceived cost is $c^\lambda=\tau+\lambda\,\tau=(1+\lambda)\,\tau$. Hence the set of Wardrop equilibria $WE(\lambda)$ equals the set of Wardrop equilibria of $\tau$ alone and does not depend on $\lambda$.
--   2. The total externality $G(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}=\langle\tau(x),x\rangle$ is the total travel time. So the minimum feasible budget is the minimum total travel time.
--   3. (the limiting step) If $m>0$ and $\dfrac{a}{m+\delta}\le\sigma$ for every $\delta>0$, then
--   $$
--   \frac{a}{m}\le\sigma .
--   $$
--
--   These are the steps in the proof of Proposition 3.1 showing that the implementability factor $\sigma(\mathcal C)$ is bounded below by the price of stability. Applied with $a=\langle\tau(x^*),x^*\rangle$ and $m=\min_{x\in\mathcal F}\langle\tau(x),x\rangle$, step 3 yields $\sigma(\mathcal C)\ge a/m$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Proposition 3.1, p. 16

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Two steps in the proof of Proposition 3.1** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 16).
1. Augment an instance with a single externality `g := τ`. For every price `λ ≥ 0` the perceived
   cost is `τ + λ τ = (1 + λ) τ`, so `WE(λ)` coincides with the set of Wardrop equilibria for `τ`
   alone, and the total externality `G(x) = ⟨τ(x), x⟩` is the total travel time.
2. If `a / (m + δ) ≤ σ` for every `δ > 0`, where `m > 0`, then `a / m ≤ σ` (`δ > 0` was
   arbitrary). -/
theorem proposition_3_1_steps (N : Inst) (τ : N.Flow → N.Flow) :
    (∀ price : Unit → ℝ, 0 ≤ price () →
      N.WE τ (fun _ : Unit => τ) price = {x | N.IsWardrop τ x}) ∧
    (∀ x : N.Flow, Inst.totalExt (fun _ : Unit => τ) () x = ∑ ip, τ x ip * x ip) ∧
    (∀ a m σ : ℝ, 0 < m → (∀ δ : ℝ, 0 < δ → a / (m + δ) ≤ σ) → a / m ≤ σ) := by sorry

end CarbonPricingTraffic
