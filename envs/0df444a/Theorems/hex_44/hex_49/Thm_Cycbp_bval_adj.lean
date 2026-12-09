-- Prove2me | Theorems.hex_44.hex_49.Thm_Cycbp_bval_adj
-- name    : Cycbp.bval_adj
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:56:21.226166+00:00
-- url     : https://prove2.me/theorems/44499002-9bb8-565b-97d2-e26eced56126
-- title:
--   Consecutive entries of a block certificate are adjacent
-- statement:
--   A *block* $b=(s,\varepsilon,\ell)$ (`Cycbp.Blk`) consists of an integer $s$, a direction $\varepsilon\in\{\text{up},\text{down}\}$ and a length $\ell\in\mathbb N$; its entries are $b(u)=s+u$ if it goes up and $b(u)=s-u$ if it goes down, for $u=0,\dots,\ell-1$, and its last entry is $\mathrm{last}(b)=b(\ell-1)$. It occupies the interval $[\mathrm{lo}(b),\mathrm{hi}(b)]$, where $\mathrm{lo}(b)=s,\ \mathrm{hi}(b)=s+\ell-1$ if it goes up and $\mathrm{lo}(b)=s-\ell+1,\ \mathrm{hi}(b)=s$ if it goes down. Two blocks $b,b'$ are *disjoint* if $\mathrm{hi}(b)<\mathrm{lo}(b')$ or $\mathrm{hi}(b')<\mathrm{lo}(b)$. For a list $B=(b_1,\dots,b_m)$ of blocks with lengths $\ell_1,\dots,\ell_m$, let $|B|=\ell_1+\dots+\ell_m$ (`Cycbp.btot`), let $B(t)$ (`Cycbp.bval`) be the entry in position $t$ (counted from $0$) of the concatenated sequence $b_1(0),\dots,b_1(\ell_1-1),b_2(0),\dots,b_m(\ell_m-1)$, and let $\mathrm{blast}(B)=\mathrm{last}(b_m)$ be the last entry of the last block.
--
--   Let $k>0$, and for an integer $x$ write $c_x$ for the vertex $x\bmod k$ of $\{0,\dots,k-1\}$. Let $G$ be a graph on $\{0,\dots,k-1\}$ that contains every cycle edge, i.e. $c_xc_{x+1}\in E(G)$ for every integer $x$. Let $B=(b_1,\dots,b_m)$ be a list of blocks, each of length at least $1$, whose jumps are edges: $c_{\mathrm{last}(b_a)}c_{s(b_{a+1})}\in E(G)$ for every $1\le a<m$, where $s(b)$ is the first entry of $b$. Then for every $t$ with $t+1<|B|$,
--   $$c_{B(t)}\,c_{B(t+1)}\in E(G).$$
--
--   Block lists encode *certificates*: runs of consecutive cycle vertices joined by jumps, which, when they form a Hamiltonian path of the current graph, show that its two ends are joined in the next round of the $C_k$-process. This is the basic tool for producing new edges in the analysis of the graph $J(k,j)$ (a $k$-cycle with one chord), which leads to the chord theorem, a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

section Path

variable {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}

theorem bval_adj (hcyc : ∀ x, G.Adj (cv hk x) (cv hk (x + 1))) :
    ∀ bs : List Blk, (∀ b ∈ bs, 1 ≤ b.len) →
      bs.IsChain (fun b b' => G.Adj (cv hk b.last) (cv hk b'.s)) →
      ∀ t, t + 1 < btot bs → G.Adj (cv hk (bval bs t)) (cv hk (bval bs (t + 1))) := by sorry

end Path

end Cycbp
