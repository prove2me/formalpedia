-- Prove2me | Theorems.hex_08.hex_fa.Thm_HypergraphUnreliability_FPRAS_Discrete_comp_stability
-- name    : HypergraphUnreliability.FPRAS.Discrete.comp_stability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:54.525123+00:00
-- url     : https://prove2.me/theorems/08fadde1-c29b-4938-8e81-6eb68e1db488
-- title:
--   The comparison unreliability is within $e^{-\varepsilon/8}$ of $u_H(p)$
-- statement:
--   Let $x$ be a valid input of Theorem 1.1 with failure probabilities $p_e$ and $u=u_H(p)$. Let $p'_e=y_e^{2L}$ be the comparison probabilities of the discrete sampler, with $y_e=k_e/2^Q$ and $k_e$ the largest $k\le2^Q$ with $(k/2^Q)^{2L}\le p_e$. Then
--   $$e^{-\varepsilon/8}\,u\ \le\ u_H(p')\ \le\ u .$$
--
--   By the choice of $k_e$, $p'_e\le p_e$, and $2^Q>64Lm\lceil\varepsilon^{-1}\rceil$ gives $p'_e\ge e^{-\varepsilon/(8m)}p_e$. The claim then follows from the stability of unreliability under multiplicative perturbations of the failure probabilities (Lemma 9.1). It holds trivially when $u=0$.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Lemma 9.1 (p. 15), applied to the discretized probabilities of the discrete sampler.

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

theorem Discrete.comp_stability (x : RawInstance) (hx : x.Valid) :
    Real.exp (-(((x.ε.val : ℚ) : ℝ) / 8)) * x.target ≤ Discrete.compTarget x ∧
      Discrete.compTarget x ≤ x.target := by sorry

end HypergraphUnreliability.FPRAS
