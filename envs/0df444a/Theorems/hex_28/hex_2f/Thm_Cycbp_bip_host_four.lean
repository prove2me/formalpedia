-- Prove2me | Theorems.hex_28.hex_2f.Thm_Cycbp_bip_host_four
-- name    : Cycbp.bip_host_four
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:18:07.341399+00:00
-- url     : https://prove2.me/theorems/282f6e51-ac6a-5752-a45a-6683d6cd7ccc
-- title:
--   Bipartite graphs: $\tau \le \lceil \log_3(m-2) \rceil$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $G$ be a bipartite graph on $m$ vertices. Then $\tau(G) \le \lceil \log_3(m-2) \rceil$, the least $\rho$ with $m - 2 \le 3^\rho$. (Connectivity is not assumed; for $m \le 3$ the bound is $0$.)
-- source:
--   No published source: this is a new result. Statement 6 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

open SimpleGraph

universe u

theorem bip_host_four {V : Type u} [Fintype V] (G : SimpleGraph V) (hcol : G.Colorable 2) :
    runTime 4 G ≤ Nat.clog 3 (Fintype.card V - 2) := by sorry

end Cycbp
