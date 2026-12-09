-- Prove2me | Theorems.hex_0f.hex_9d.Thm_Cycbp_caseC
-- name    : Cycbp.caseC
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:06:22.326918+00:00
-- url     : https://prove2.me/theorems/0f9db60b-24c0-5df0-bad8-eead648a447d
-- title:
--   A cycle with a vertex attached, case (C), $k\ge7$: two off-cycle vertices with landing data become adjacent
-- statement:
--   Let $k\ge 1$ and let $c_0,\dots,c_{k-1}$ be distinct vertices of a vertex set $V$; indices are read modulo $k$, i.e. $c_j:=c_{j \bmod k}$ for every integer $j$. Let $H$ be a graph on $V$ containing the $k$-cycle $C=c_0c_1\cdots c_{k-1}c_0$, that is, $c_jc_{j+1}$ is an edge of $H$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is none of the $c_i$. Let $k\ge7$ be odd. Say that a vertex $x$ has *landing data* $(\ell,s)$ if $1\le \ell$, $\ell+3\le k$, and $H$ contains a path $x=a_0,a_1,\dots,a_\ell=c_s$ on $\ell+1$ vertices whose first $\ell$ vertices $a_0,\dots,a_{\ell-1}$ are off the cycle. Here, for a natural number $k$ and a graph $H$, the $C_k$-bootstrap process is the sequence $H_0=H$, $H_{i+1}=H_i\cup\{xy : x\neq y,\ H_i \text{ contains a path on exactly } k \text{ vertices from } x \text{ to } y\}$, so that each round adds simultaneously every pair that would close a copy of the cycle $C_k$. If $x\neq y$ are vertices off the cycle, $x$ with landing data $(\ell,s)$ and $y$ with landing data $(\ell',s')$, then
--
--   $$xy\in E\big(H_{(k-1)/2}\big).$$
--
--   It is one of the cases of the paper's theorem 'a cycle with a vertex attached', which the Lean development applies to $H=G_1$ to prove the 'close pairs' theorem, a step of the proof of Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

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

theorem caseC (hk7 : 7 ≤ k) (hko : k % 2 = 1) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y)
    {ℓ ℓ' : ℕ} {s s' : ℤ} (hlx : Land hk (c := c) (H := H) x ℓ s)
    (hly : Land hk (c := c) (H := H) y ℓ' s') : (proc k H ((k - 1) / 2)).Adj x y := by sorry

end Walk

end Cycbp
