-- Prove2me | Theorems.hex_2c.hex_e8.Thm_HypergraphUnreliability_FPRAS_Discrete_output_guarantee
-- name    : HypergraphUnreliability.FPRAS.Discrete.output_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:46:47.824656+00:00
-- url     : https://prove2.me/theorems/2ce834fb-42e3-4c26-b658-94f3b020bb3d
-- title:
--   Discrete sampler: $\Pr[|\hat u-u_H(p)|\le\varepsilon u_H(p)]\ge1-\delta$
-- statement:
--   The approximation guarantee of the discrete protected-pair sampler (definition `HypergraphUnreliability_FPRAS_DiscreteSampler`).
--
--   Let $x$ be a valid input of Theorem 1.1: an explicit hypergraph on $n$ vertices with labeled edges, rational failure probabilities $p_e\in[0,1]$, and rational $\varepsilon,\delta\in(0,1)$. Write $u=u_H(p)$ for its all-terminal unreliability and $\hat u(\omega)$ for the output of the sampler on the bit stream $\omega$. Then:
--
--   1. $0\le\hat u(\omega)\le1$ for every bit stream $\omega$;
--   2. for every $T$ at least the sampler's fixed bit budget, under $T$ independent fair bits
--   $$\Pr\big[\,|\hat u-u|\le\varepsilon\,u\,\big]\ \ge\ 1-\delta .$$
--
--   This is the correctness half of Theorem 1.1 for this algorithm; together with the polynomial cost of the sampler it yields the theorem. The boundary cases $n\le1$, $u=0$ and $p_e\in\{0,1\}$ are included.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Theorem 1.1 (p. 2) and its proof (pp. 15-16), here for the discrete sampler HypergraphUnreliability_FPRAS_DiscreteSampler.

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

theorem Discrete.output_guarantee (x : RawInstance) (hx : x.Valid) (T : ℕ)
    (hT : Discrete.totalBits x ≤ T) :
    (∀ ω : ℕ → Bool, 0 ≤ Discrete.output x ω ∧ Discrete.output x ω ≤ 1) ∧
    1 - ((x.δ.val : ℚ) : ℝ) ≤ fairProb T (fun ω =>
      |((Discrete.output x (tapeBit ω) : ℚ) : ℝ) - x.target| ≤ ((x.ε.val : ℚ) : ℝ) * x.target) := by sorry

end HypergraphUnreliability.FPRAS
