-- Prove2me | Theorems.hex_40.hex_05.Thm_CarbonPricingTraffic_edge_state_count
-- name    : CarbonPricingTraffic.edge_state_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:16:36.713482+00:00
-- url     : https://prove2.me/theorems/4005dcaf-1bc6-576f-bb1e-12e0044e3171
-- title:
--   At most $2^{|I||E|}(K+1)^{|E|}$ equilibrium edge states
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with commodities $I$, separable, continuous, strictly increasing, piecewise affine travel times $\tau_e$ having at most $K+1$ affine parts (breakpoints $\delta_{e,1}<\dots<\delta_{e,K}$), and edge charges $g_e\ge0$. For a flow $x$ at price $\lambda$, its **edge state** is the pair $\mathcal S(x,\lambda)=(S,\ell)$ where
--
--   1. $S\subseteq I\times E$ is the support: the pairs $(i,e)$ such that commodity $i$ sends positive flow over edge $e$;
--   2. $\ell\in\{0,1,\dots,K\}^E$ records, for every edge $e$, the affine part of $\tau_e$ that is active at the load $x_e$.
--
--   **Claim.** The set of edge states that are realised by Wardrop equilibria,
--   $$
--   \Sigma=\{\mathcal S(x,\lambda)\;:\;\lambda\ge0,\ x\in WE(\lambda)\},
--   $$
--   is finite, and
--   $$
--   |\Sigma|\;\le\;2^{|I||E|}\,(K+1)^{|E|}.
--   $$
--
--   This is the counting step that ends the proof of Theorem 5.1: the equilibrium curve $\lambda\mapsto x(\lambda)$ consists of one affine part per realised edge state, so it has $O\big(2^{|I||E|}(K+1)^{|E|}\big)$ breakpoints, and the bisection procedure for Theorem 5.1 stops after at most $|\Sigma|$ midpoint steps.
--
--   **Formalization Note.** The edge state is `edgeState`, valued in `Finset (Fin nI × Fin nE) × (Fin nE → Fin (K+1))`; Wardrop equilibria at price $\lambda$ are `WEq hN λ`; the cardinality is `Set.ncard`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1, p. 31 ('Since there are at most as many function parts as there are possible edge states, it follows that the equilibrium curve has at most O(2^{|I||E|}(K+1)^{|E|}) many function parts'); edge states defined p. 29

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- The number of edge states (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, proof of Theorem 5.1, p. 31: "Since there are at most as many function
parts as there are possible edge states, it follows that the equilibrium curve has at most
`O(2^{|I||E|}(K+1)^{|E|})` many function parts"). The edge states `(S(λ), ℓ(λ))` of Wardrop
equilibria at prices `λ ≥ 0` form a finite set with at most `2^{|I||E|}(K+1)^{|E|}` elements. -/
theorem edge_state_count (N : PANetwork) (hN : N.WellFormed) :
    {st | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ N.WEq hN s, st = N.edgeState y s}.Finite ∧
      {st | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ N.WEq hN s, st = N.edgeState y s}.ncard ≤
        2 ^ (N.nI * N.nE) * (N.K + 1) ^ N.nE := by sorry

end CarbonPricingTraffic
