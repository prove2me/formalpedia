-- Prove2me | Theorems.hex_20.hex_8d.Thm_TCS500_Atlas_TCS6658
-- name    : TCS500.Atlas.TCS6658
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:35.497923+00:00
-- url     : https://prove2.me/theorems/208deaa2-14ef-5760-9c70-73a2d5a99446
-- title:
--   Polynomial smoothed complexity of FLIP for Max-Cut (TCS-6658)
-- statement:
--   Are there absolute constants $C,a,b>0$ such that, for every $n\ge 1$, every simple undirected graph G on n vertices, every $\varphi \ge 1/2$ and every collection of independent edge-weight distributions supported on $[- 1,1]$ with probability densities bounded by $\varphi$, the expected length of the longest strictly improving single-vertex-flip path is at most $C(n+1)^{a}(1+\varphi )^{b}$?
--
--   The graph and one Lebesgue-measurable density $f_{e}$ for each edge are chosen adversarially before the random weights. Each $f_{e}$ is nonnegative, integrates to 1 on $[- 1,1]$, and is at most $\varphi$ almost everywhere; weights $w_{e}$ are sampled independently once from these densities and then held fixed. They may be negative and need not be identically distributed. A cut is a subset $S\subseteq V$, with value $W_w(S)=\sum_{\{u,v\}\in E,\;|\{u,v\}\cap S|=1}w_{\{u,v\}}$. A legal step replaces S by $S\triangle \{v\}$ for one vertex v, and requires a strictly larger cut value. Define $L(G,w)$ as the largest number of steps in any such path, maximized over all starting cuts and all choices of improving vertices after w is known; set $L=0$ if there is no step. There are finitely many cuts and strict improvement prevents revisiting one, so $L\le 2^{n}- 1$ and its expectation is well-defined. The expectation is over w alone, with the maximum over paths inside it. The resource counted is improving steps, not the bit cost of exact real arithmetic or of sampling distributions. The target concerns all graphs and all allowed densities with one common polynomial. A run ends at a single-flip local maximum, which need not maximize cut value globally.
--
--   Prove the displayed universal polynomial bound on $E_{w}[L(G,w)]$, or prove its logical negation by exhibiting admissible families that exceed every such polynomial. A bound for selected graph classes or for one favorable pivot rule does not establish the proposition. A rare long path or an unperturbed worst-case instance alone does not refute an expected bound under these density constraints.
-- source:
--   TCS-6658, Polynomial smoothed complexity of FLIP for Max-Cut, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6658. Gregory Schwartzman Local Max-Cut on Sparse Graphs, ESA 2024, article 98, pp. 98:1–98:6. §1 gives the independent bounded-density model; Theorem 1 and its proof give expectation and tail bounds for bounded arboricity. The low-degree Gaussian result has an explicit model caveat in footnote 2. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2024.98. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Continuous.lean (Atlas500.GroupC.TCS6658).

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

theorem TCS500.Atlas.TCS6658 :
    Atlas500.GroupC.TCS6658 := by sorry
