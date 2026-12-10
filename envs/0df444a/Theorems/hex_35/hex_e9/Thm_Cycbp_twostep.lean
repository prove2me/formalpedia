-- Prove2me | Theorems.hex_35.hex_e9.Thm_Cycbp_twostep
-- name    : Cycbp.twostep
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:01:05.090498+00:00
-- url     : https://prove2.me/theorems/35e9e7ab-bc30-5c14-beae-ea5f2a498b89
-- title:
--   Two-step walk around a $k$-cycle (Lemma 4.2)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 5$ be odd. Let $H$ be a graph and let $c_0, \dots, c_{k-1}$ be distinct vertices with $c_x c_{x+1} \in E(H)$ for all $x$ (indices modulo $k$), so that $C = c_0 c_1 \cdots c_{k-1} c_0$ is a $k$-cycle of $H$. Let $u$ be a vertex not on $C$ and suppose $u c_j$ is an edge of $H_r$ for some $r \ge 0$ and some integer $j$. Then for every integer $\beta$ with $-2k \le \beta < 2k$ and $\beta \not\equiv \pm 1 \pmod k$, the pair $u c_{j+\beta}$ is an edge of $H_{r + (k-3)/2}$. The paper's lemma gives a round count depending on $\beta$; this is its uniform form (the 'in particular' sentence), with $(k-3)/2 = h - 1$.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 4.1 (Four moves around a cycle), Lemma 4.2 (two-step walk).

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Walk

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

theorem twostep (hk5 : 5 ≤ k) (hko : k % 2 = 1) {u : V} (hu : Off c u) {r : ℕ} {j : ℤ}
    (h : (proc k H r).Adj u (cyc hk c j)) {β : ℤ} (h0 : -2 * (k : ℤ) ≤ β) (h1 : β < 2 * k)
    (hn : NotPM1 k β) : (proc k H (r + (k - 3) / 2)).Adj u (cyc hk c (j + β)) := by sorry

end Walk

end Cycbp
