-- Prove2me | Theorems.hex_28.hex_fb.Thm_Cycbp_close_pairs
-- name    : Cycbp.close_pairs
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:34:50.422651+00:00
-- url     : https://prove2.me/theorems/28fb357a-7c50-5106-b3cd-bac6372373d0
-- title:
--   Close pairs: vertices joined by a short path become adjacent by round $(k+1)/2$ (odd $k$)
-- statement:
--   Let $k\ge5$ be odd and let $G$ be a graph on a finite vertex set $V$. Let $x\neq y$ be non-adjacent vertices of $G$ joined by a path on $d+1$ vertices, where $d+2\le k$. Assume moreover that
--
--   1. $G$ contains a path on exactly $k$ vertices from some vertex $a$ to some vertex $b$, and $a$ lies in the connected component of $x$;
--   2. the connected component of $x$ has at least $k+1$ vertices.
--
--   A *path on $m$ vertices* from $x$ to $y$ is a sequence $p_0,\dots,p_{m-1}$ of distinct vertices with $p_0=x$, $p_{m-1}=y$ and $p_ip_{i+1}$ an edge for every $i<m-1$. Here, for a natural number $k$ and a graph $G$, the $C_k$-bootstrap process is the sequence $G_0=G$, $G_{i+1}=G_i\cup\{xy : x\neq y,\ G_i \text{ contains a path on exactly } k \text{ vertices from } x \text{ to } y\}$, so that each round adds simultaneously every pair that would close a copy of the cycle $C_k$. Then
--
--   $$xy\in E\big(G_{(k+1)/2}\big).$$
--
--   This is the 'close pairs' theorem of the paper's section on close pairs, the counterpart for pairs at short distance of the 'far pairs' theorem; it is a step of the proof of Theorem 1.2 for odd $k$. Its proof combines the extraction lemma with the theorem 'a cycle with a vertex attached'.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

open Classical in

theorem close_pairs [Fintype V] (hk5 : 5 ≤ k) (hko : k % 2 = 1) {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hna : ¬ G.Adj x y) {d : ℕ} {p : ℕ → V} (hP : IsPathFn G (d + 1) p x y)
    (hd : d + 2 ≤ k) {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b) (hreach : G.Reachable x a)
    (hbig : k + 1 ≤ (Finset.univ.filter (G.Reachable x)).card) :
    (proc k G ((k + 1) / 2)).Adj x y := by sorry

end Cycbp
