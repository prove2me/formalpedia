-- Prove2me | Theorems.hex_2c.hex_ad.Thm_Cycbp_farBip_T_le_rE
-- name    : Cycbp.farBip_T_le_rE
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:48:44.752289+00:00
-- url     : https://prove2.me/theorems/2cad9b56-6ca1-5da9-94c6-3f228b30c83b
-- title:
--   $n\ge (k-1)^T$ implies $r_E(n,k)\ge T$
-- statement:
--   Let $k\ge 4$, $T\ge 2$ and $n$ be natural numbers. Let $r_E(n,k)$ (`Cycbp.rE n k`) be the least natural number $\rho$ with $2n+k^2-5k\le (k-1)^\rho$, that is, $r_E(n,k)=\lceil\log_{k-1}(2n+k^2-5k)\rceil$ (the argument $2n+k^2-5k$ is computed in the natural numbers, truncated at $0$; this only matters for $k=4$, $n\le 1$, where $r_E=0$). If
--
--   $$
--   (k-1)^T\le n,
--   $$
--
--   then
--
--   $$
--   T\le r_E(n,k).
--   $$
--
--   This is used to choose the threshold $N$ in the bipartite far case of the even-$k$ upper bound in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó: once $n\ge (k-1)^T$, the time $r_E(n,k)$ exceeds the fixed time $T$ needed for pairs at short distance.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

theorem farBip_T_le_rE {k n T : ℕ} (hk : 4 ≤ k) (hT : 2 ≤ T) (hn : (k - 1) ^ T ≤ n) :
    T ≤ rE n k := by sorry

end Cycbp
