-- Prove2me | Theorems.hex_11.hex_c0.Thm_Cycbp_JJ_blocks
-- name    : Cycbp.JJ_blocks
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:57:05.668073+00:00
-- url     : https://prove2.me/theorems/11c0e52e-f4a4-5328-a6a0-a400bfe40539
-- title:
--   Block certificates in $J_i$ give edges of $J_{i+1}$
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   A *block* $b=(s,\varepsilon,\ell)$ (`Cycbp.Blk`) consists of an integer $s$, a direction $\varepsilon\in\{\text{up},\text{down}\}$ and a length $\ell\in\mathbb N$; its entries are $b(u)=s+u$ if it goes up and $b(u)=s-u$ if it goes down, for $u=0,\dots,\ell-1$, and its last entry is $\mathrm{last}(b)=b(\ell-1)$. It occupies the interval $[\mathrm{lo}(b),\mathrm{hi}(b)]$, where $\mathrm{lo}(b)=s,\ \mathrm{hi}(b)=s+\ell-1$ if it goes up and $\mathrm{lo}(b)=s-\ell+1,\ \mathrm{hi}(b)=s$ if it goes down. Two blocks $b,b'$ are *disjoint* if $\mathrm{hi}(b)<\mathrm{lo}(b')$ or $\mathrm{hi}(b')<\mathrm{lo}(b)$. For a list $B=(b_1,\dots,b_m)$ of blocks with lengths $\ell_1,\dots,\ell_m$, let $|B|=\ell_1+\dots+\ell_m$ (`Cycbp.btot`), let $B(t)$ (`Cycbp.bval`) be the entry in position $t$ (counted from $0$) of the concatenated sequence $b_1(0),\dots,b_1(\ell_1-1),b_2(0),\dots,b_m(\ell_m-1)$, and let $\mathrm{blast}(B)=\mathrm{last}(b_m)$ be the last entry of the last block.
--
--   Let $k\ge2$, let $j,i$ be natural numbers, and let $B=(b_1,\dots,b_m)$, $m\ge1$, be a list of blocks, $\mathrm{lo}$ an integer, and $x,y$ integers such that:
--   1. every block has length at least $1$, and $|B|=k$;
--   2. every block lies in the window $[\mathrm{lo},\mathrm{lo}+k-1]$, i.e. $\mathrm{lo}\le\mathrm{lo}(b_a)$ and $\mathrm{hi}(b_a)<\mathrm{lo}+k$;
--   3. the blocks are pairwise disjoint;
--   4. every jump is an edge of $J_i$: $c_{\mathrm{last}(b_a)}c_{s(b_{a+1})}\in E(J_i)$ for $1\le a<m$, where $s(b)$ is the first entry of $b$;
--   5. $x\in\{s(b_1),\,s(b_1)-k,\,s(b_1)+k\}$ and $y\in\{\mathrm{blast}(B),\,\mathrm{blast}(B)-k,\,\mathrm{blast}(B)+k\}$.
--
--   Then
--   $$c_x c_y\in E(J_{i+1}).$$
--
--   This is the form in which certificates are applied to the process on $J(k,j)$; the allowance of $\pm k$ in $x,y$ lets the endpoints be named in any convenient coordinates. It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

section Use

variable {k : ℕ}

theorem JJ_blocks (hk2 : 2 ≤ k) {j i : ℕ} (b : Blk) (bs : List Blk) (lo : ℤ) (x y : ℤ)
    (hlen : ∀ c ∈ b :: bs, 1 ≤ c.len) (htot : btot (b :: bs) = k)
    (hwin : ∀ c ∈ b :: bs, lo ≤ c.lo ∧ c.hi < lo + k)
    (hdisj : (b :: bs).Pairwise Disj)
    (hjump : (b :: bs).IsChain (fun c c' => (JJ k j i).Adj (cv (by omega) c.last) (cv (by omega) c'.s)))
    (hx : x = b.s ∨ x + k = b.s ∨ x = b.s + k)
    (hy : y = blast (b :: bs) ∨ y + k = blast (b :: bs) ∨ y = blast (b :: bs) + k) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by sorry

end Use

end Cycbp
