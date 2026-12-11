-- Prove2me | Theorems.hex_09.hex_6d.Thm_Cycbp_upper_four
-- name    : Cycbp.upper_four
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:19:26.54756+00:00
-- url     : https://prove2.me/theorems/096d3bf8-edb3-5e84-9349-5a8a0d8a52ad
-- title:
--   Upper bound: $\tau(G) \le \lceil \log_3(2n-4) \rceil$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $G$ be a graph on $n$ vertices. Then $\tau(G) \le \lceil \log_3(2n-4) \rceil$, the least $\rho$ with $2n - 4 \le 3^\rho$. (Stated for every natural number $n$; for $n \le 2$ the bound is $0$.)
-- source:
--   No published source: this is a new result. Statement 10 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem upper_four (n : ℕ) (G : SimpleGraph (Fin n)) : runTime 4 G ≤ rE n 4 := by sorry

end Cycbp
