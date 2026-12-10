-- Prove2me | Theorems.hex_43.hex_24.Thm_Cycbp_PP_adj_iff
-- name    : Cycbp.PP_adj_iff
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:01:13.900505+00:00
-- url     : https://prove2.me/theorems/43242286-342f-5773-8794-ed1661dac4a3
-- title:
--   Edges of the path $P_n$ after $i \ge 2$ rounds (Theorem 5.8)
-- statement:
--   Let $k \ge 5$ be odd, $n \ge 2k-2$ and $i \ge 2$. Let $P_n$ be the path on $\{0, \dots, n-1\}$ with edges $\{j, j+1\}$ and let $P_n^i$ be the graph after $i$ rounds of the $C_k$-process started at $P_n$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge). Two vertices $x < y$ are adjacent in $P_n^i$ if and only if $(k-1)^i - (y - x) = \alpha(k-2) + \beta k$ for some integers $\alpha, \beta \ge 0$.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 5.4 (Every round), Theorem 5.8 (paths, every round); stated in the introduction as part of Theorem 1.5.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem PP_adj_iff {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) {x y : Fin n} (hxy : x.val < y.val) :
    (PP k n i).Adj x y ↔ InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val)) := by sorry

end Cycbp
