-- Prove2me | Theorems.hex_35.hex_47.Thm_ExactDynamicSSSP_ExpectedUpdate_subcritical_totalHop
-- name    : ExactDynamicSSSP.ExpectedUpdate.subcritical_totalHop
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:30:47.904126+00:00
-- url     : https://prove2.me/theorems/3547322d-aa31-5189-9288-07b258598ca1
-- title:
--   Subcritical total hop count $A_j\le 16j/n$
-- statement:
--   Let $H_x$ be the hop count of the certified shortest path from $s$ to $x$ in the tree computed by initialization ($H_s=0$, and $H_x=0$ if $x$ is unreachable), and let $A_j=\mathbb E_j\sum_x H_x$ under $\mathcal G_{n,j}$ with independent $U[0,C)$ weights, $C>0$.
--
--   **Claim.** If $4j\le 3n$ then
--
--   $$A_j\le\frac{16\,j}{n}.$$
--
--   Each vertex at depth $k$ is the endpoint of a distinct simple $k$-arc path from $s$, so $\sum_xH_x\le\sum_{k\ge1}kP_k$; with $\mathbb E_jP_k\le(j/n)^k$ and $\lambda=j/n\le3/4$ this gives $A_j\le\lambda/(1-\lambda)^2\le16\lambda$. This is the subcritical part of Theorem 6.3.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, proof of Theorem 6.3, p. 11 ("For $1\le j\le 3n/4$ ... $A_j\le\sum_k k(j/n)^k=O(j/n)$")

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Subcritical total hop count: for `j ≤ 3n/4`, `A_j = 𝔼_j Σ_x H_x ≤ 16 j / n`. -/
theorem subcritical_totalHop {n : ℕ} (C : ℝ) (hC : 0 < C) (s : Fin n) (j : ℕ)
    (hj : 4 * j ≤ 3 * n) : totalHop n C s j ≤ ENNReal.ofReal (16 * (j : ℝ) / n) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
