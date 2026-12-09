-- Prove2me | Theorems.hex_2c.hex_55.Thm_Cycbp_ellE_arith
-- name    : Cycbp.ellE_arith
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:45:12.921476+00:00
-- url     : https://prove2.me/theorems/2c557755-9ee5-51cc-a660-2d2eee3a7526
-- title:
--   Arithmetic of the path length $\ell(n,k)$ for the even-case lower bound
-- statement:
--   Let $r_E(n,k)$ (`rE n k`) be the least $\rho\in\mathbb N$ with $2n+k^2-5k\le (k-1)^\rho$, the argument computed with natural-number (truncated) subtraction; this is $\lceil\log_{k-1}(2n+k^2-5k)\rceil$, the value claimed for $M_{C_k}(n)$ in Theorem 1.2 of the paper when $k$ is even.
--
--   Let $\ell(n,k)$ (`ellE n k`) be $\bigl((k-1)^{r-1}+5k-5-k^2\bigr)/2$ with $r=r_E(n,k)$, computed in natural numbers (truncated subtraction, rounded-down division).
--
--   Let $k\ge 4$ be even and $n\ge 2k^3$. Writing $r=r_E(n,k)$ and $\ell=\ell(n,k)$:
--
--   1. $k^2\le \ell$;
--   2. $\ell+3\le n$;
--   3. $2\le r$;
--   4. $$2\ell+k^2=(k-1)^{r-1}+5k-5 .$$
--
--   This support lemma checks that the choice $\ell=\ell(n,k)$ of the path-with-triangle graph meets the hypotheses of the lower-bound lemmas and fits into $n$ vertices, in the even case of Theorem 1.2 of the paper.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_6a.hex_7c.Def_FMS1_Even_Lower_Ell

namespace Cycbp

theorem ellE_arith {n k : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * k ^ 3 ≤ n) :
    k ^ 2 ≤ ellE n k ∧ ellE n k + 3 ≤ n ∧ 2 ≤ rE n k ∧
      2 * ellE n k + k ^ 2 = (k - 1) ^ (rE n k - 1) + 5 * k - 5 := by sorry

end Cycbp
