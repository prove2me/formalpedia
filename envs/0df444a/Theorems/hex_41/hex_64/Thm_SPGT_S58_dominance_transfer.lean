-- Prove2me | Theorems.hex_41.hex_64.Thm_SPGT_S58_dominance_transfer
-- name    : SPGT.S58.dominance_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:14:38.857133+00:00
-- url     : https://prove2.me/theorems/41641d60-1f1c-56cb-a8a8-513d2e327559
-- title:
--   CRST 7.5: dominance survives replacing one rung (via 7.4)
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph, and $L(H)$ an appearance of $J$ in $G$: for each edge $uv$ of $J$ the branch $B_{uv}$ of $H$ gives an induced path $R_{uv}=L(B_{uv})$ of $G$ (the *rung*), and for each vertex $v$ of $J$ the clique $N_v=\delta_H(v)$ consists of the first vertices of the rungs at $v$. Let $L(H')$ be a second appearance of $J$ in $G$ with rungs $R'_{uv}$, which agrees with $L(H)$ on every edge of $J$ except possibly one edge $b_1b_2$. Let $c_1c_2$ be an edge of $J$ such that both $R_{c_1c_2}$ and $R'_{c_1c_2}$ have an odd number $\ge 3$ of vertices (i.e. the branches $B_{c_1c_2}$, $B'_{c_1c_2}$ have odd length $\ge3$), and if $b_1b_2=c_1c_2$ assume that $R_{c_1c_2}$ and $R'_{c_1c_2}$ have a common end. If a vertex $y$ is $B_{c_1c_2}$-dominant with respect to $L(H)$, i.e. $y$ is nonadjacent to at most one vertex of $N_{c_1}$ and to at most one vertex of $N_{c_2}$, then $y$ is $B'_{c_1c_2}$-dominant with respect to $L(H')$:
--
--   $$|\{x\in N'_{c_i}: xy\notin E(G)\}|\le 1\qquad (i=1,2).$$
--
--   This is the step of the proof of 7.5 where, after the rung of $b_1b_2$ is replaced, 7.1 provides three tracks from $c_1$ to $c_2$ whose line graphs form prisms in $L(H)$ and in $L(H')$ related as in 7.4, so that 7.4 transfers the dominance of $y$.
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Ann. Math. 164 (2006), §7, proof of 7.5, claim (2), pp. 95–97 ("we claim that every $y\in Y$ is $B_{c_1c_2}$-dominant with respect to $L(H')$", p. 96)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_3d.hex_0e.Def_SPGT_S58f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S58

theorem dominance_transfer {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (R R' : W → W → List V) (hR : IsAppearance J G R) (hR' : IsAppearance J G R')
    (b₁ b₂ : W) (hagree : ∀ u v, J.Adj u v → s(u, v) ≠ s(b₁, b₂) → R' u v = R u v)
    (c₁ c₂ : W) (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length)
    (hodd' : Odd (R' c₁ c₂).length) (h3' : 3 ≤ (R' c₁ c₂).length)
    (hend : s(c₁, c₂) = s(b₁, b₂) →
      (R' c₁ c₂).getLast? = (R c₁ c₂).getLast? ∨ (R' c₁ c₂).head? = (R c₁ c₂).head?)
    (y : V) (hy : IsDominant J G R c₁ c₂ y) : IsDominant J G R' c₁ c₂ y := by sorry

end SPGT.S58
