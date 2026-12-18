-- Prove2me | Theorems.hex_1d.hex_81.Thm_CarbonPricingTraffic_theorem_5_2_constant_externality
-- name    : CarbonPricingTraffic.theorem_5_2_constant_externality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:07:54.297967+00:00
-- url     : https://prove2.me/theorems/1d814c25-14d6-5f79-a631-d8d2b9201418
-- title:
--   Theorem 5.2 (proof): equal path externalities give minimal price $0$
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times, constant externality factors $g_e\ge0$ and total externality
--
--   $$G(x)=\sum_{(i,p)} g_{i,p}\,x_{i,p},\qquad g_{i,p}=\sum_{e\in p} g_e .$$
--
--   Suppose that every commodity $i\in I$ has paths of equal externality: $g_{i,p}=g_{i,q}$ for all $p,q\in\mathcal P_i$. Let $B$ be a feasible budget, so that $G(x)\le B$ for some feasible flow $x$. Then:
--
--   1. $G$ is constant on the set of feasible flows;
--   2. the least price $\lambda\ge0$ for which some equilibrium $x\in WE(\lambda)$ satisfies $G(x)\le B$ is $\lambda=0$.
--
--   This disposes of the degenerate case $I_0=I$ in the proof of Theorem 5.2, where no price can change the externality. The binary search is needed only when some commodity has paths of different externality.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2 (p. 32), third paragraph (the case I_0 = I)

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Theorem 5.2, the case `I₀ = I`** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing
in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 32). If for every commodity all
its paths have the same externality `∑_{e∈p} g_e`, then all feasible flows have the same total
externality, and for a feasible budget `B` the minimal price `λ ≥ 0` with an equilibrium
respecting `B` is `λ = 0`. -/
theorem theorem_5_2_constant_externality (N : PANetwork) (hN : N.WellFormed) (B : ℝ)
    (hconst : ∀ (i : Fin N.nI) (p q : N.SPath i), N.pathExt ⟨i, p⟩ = N.pathExt ⟨i, q⟩)
    (hfeas : ∃ x ∈ (N.toInst hN).feasible, N.Gx x ≤ B) :
    (∀ x ∈ (N.toInst hN).feasible, ∀ y ∈ (N.toInst hN).feasible, N.Gx x = N.Gx y) ∧
      IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} 0 := by sorry

end CarbonPricingTraffic
