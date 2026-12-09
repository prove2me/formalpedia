-- Prove2me | Theorems.hex_26.hex_22.Thm_Cycbp_JJ_top_half
-- name    : Cycbp.JJ_top_half
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:15:35.355348+00:00
-- url     : https://prove2.me/theorems/26226bff-ab9d-5e82-81e5-889f163e2256
-- title:
--   Cycle with one chord percolates to complete within $(k-1)/2$ rounds for odd $k$
-- statement:
--   Let $k \ge 5$ be odd and let $2 \le j$ with $j + 2 \le k$. Let $J(k,j)$ be the graph on the vertex set $\{0, 1, \dots, k-1\}$ consisting of the Hamiltonian cycle $0,1,\dots,k-1,0$ together with the single chord $\{0, j\}$ (\texttt{Cycbp.Jg}). Consider the $C_k$-bootstrap process (`Cycbp.proc`): starting from $G_0 = J(k,j)$, the graph $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ of distinct vertices that are joined in $G_i$ by a simple path on exactly $k$ vertices, so that the new edge completes a copy of the cycle $C_k$. Then $G_{(k-1)/2}$ is the complete graph $K_k$:
--
--   $$
--   \mathrm{proc}\ k\ (J(k,j))\ ((k-1)/2) = K_k .
--   $$
--
--   This is the key percolation step for graphs on exactly $k$ vertices in the upper-bound proof of Theorem 1.2 of Fabian, Morris and Szabo: after one round an arbitrary graph on $k$ vertices possessing a Hamiltonian path and a chord contains a copy of some $J(k,j)$, and monotonicity of the process then finishes the bound $\tau_k(G) \le (k+1)/2$. It is also the tight analysis of the extremal cycle-with-one-chord graphs.
--
--   **Formalization Note** The graph $J(k,j)$ is `Cycbp.Jg` from `Definitions.Def_Cycbp_ChordBase`, and its process is `Cycbp.proc` from `Definitions.Def_Cycbp_Basic`; the complete graph is `\u22a4` (`SimpleGraph` top).
-- source:
--   https://arxiv.org/abs/2308.00498v3 (Fabian, Morris, Szabo, Slow graph bootstrap percolation I: Cycles, Theorem 1.2 upper-bound proof; $J(k,j)$ percolation on $k$ vertices)

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

theorem JJ_top_half {k j : ℕ} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (hj2 : 2 ≤ j)
    (hjk : j + 2 ≤ k) : proc k (Jg k j) ((k - 1) / 2) = ⊤ := by sorry

end Cycbp
