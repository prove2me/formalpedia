-- Prove2me | Theorems.hex_1d.hex_9a.Thm_Cycbp_caseC5
-- name    : Cycbp.caseC5
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:06:40.427021+00:00
-- url     : https://prove2.me/theorems/1d9afccc-e62e-5dee-9d32-8e9d9d973731
-- title:
--   A cycle with a vertex attached, case $k=5$: two vertices attached to a 5-cycle become adjacent by round 2
-- statement:
--   Let $c_0,\dots,c_4$ be distinct vertices of a vertex set $V$, with indices read modulo $5$ ($c_j:=c_{j\bmod 5}$ for $j\in\mathbb Z$), and let $H$ be a graph on $V$ containing the $5$-cycle $c_0c_1c_2c_3c_4c_0$, i.e. $c_jc_{j+1}\in E(H)$ for all $j\in\mathbb Z$. Let $x\neq y$ be vertices that are none of the $c_i$, and suppose $xc_s$ and $yc_{s'}$ are edges of $H$ for some integers $s,s'$. Here, for a natural number $k$ and a graph $H$, the $C_k$-bootstrap process is the sequence $H_0=H$, $H_{i+1}=H_i\cup\{xy : x\neq y,\ H_i \text{ contains a path on exactly } k \text{ vertices from } x \text{ to } y\}$, so that each round adds simultaneously every pair that would close a copy of the cycle $C_k$. Then, for the $C_5$-process,
--
--   $$xy\in E(H_2).$$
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

omit hc hcyc in

theorem caseC5 (hk : 0 < 5) {c : Fin 5 → V} (hc : Function.Injective c) {H : SimpleGraph V}
    (hcyc : CycOf hk c H) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y) {s s' : ℤ}
    (hxs : H.Adj x (cyc hk c s)) (hys : H.Adj y (cyc hk c s')) : (proc 5 H 2).Adj x y := by sorry

end Walk

end Cycbp
