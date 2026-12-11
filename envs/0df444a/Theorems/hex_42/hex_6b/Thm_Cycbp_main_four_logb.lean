-- Prove2me | Theorems.hex_42.hex_6b.Thm_Cycbp_main_four_logb
-- name    : Cycbp.main_four_logb
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:22:40.946987+00:00
-- url     : https://prove2.me/theorems/426b2d0e-de1b-568a-ad90-670ae28b9e4f
-- title:
--   The maximum running time of the $C_4$-process
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. For every $n \ge 5$: $$M_{C_4}(n) = \bigl\lceil \log_3(2n - 4) \bigr\rceil .$$
-- source:
--   No published source: this is a new result. Statement 15 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

open SimpleGraph

theorem main_four_logb (n : ℕ) (hn : 5 ≤ n) :
    maxRunTime 4 n = ⌈Real.logb 3 (2 * (n : ℝ) - 4)⌉₊ := by sorry

end Cycbp
