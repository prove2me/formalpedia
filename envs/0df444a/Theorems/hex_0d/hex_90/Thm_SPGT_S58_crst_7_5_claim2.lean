-- Prove2me | Theorems.hex_0d.hex_90.Thm_SPGT_S58_crst_7_5_claim2
-- name    : SPGT.S58.crst_7_5_claim2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:30.256074+00:00
-- url     : https://prove2.me/theorems/0d9020a3-bf2b-5766-b8ce-0364fd0ce965
-- title:
--   CRST 7.5, claim (2): no path from $S$ to $T$ avoiding $X_0\cup X_1\cup Y$
-- statement:
--   This is claim (2) in the proof of CRST 7.5.
--
--   Let $G$ be a Berge graph, $J$ a 3-connected graph and $L(H)$ an appearance of $J$ in $G$, with rungs $R_{uv}=L(B_{uv})$ and cliques $N_v=\delta_H(v)$. Let $c_1c_2$ be an edge of $J$ whose branch $B_{c_1c_2}$ has odd length $\ge 3$. Let $Y\neq\emptyset$ be a maximal anticonnected set of $B_{c_1c_2}$-dominant vertices (each nonadjacent to at most one vertex of $N_{c_1}$ and at most one of $N_{c_2}$), let $X$ be the set of $Y$-complete vertices, $X_1=X\cap(N_{c_1}\cup N_{c_2})$, $X_0=X\setminus V(L(H))$, and
--   $$S=V(R_{c_1c_2})\setminus X_1,\qquad T=\bigl(V(L(H))\setminus V(R_{c_1c_2})\bigr)\setminus X_1 .$$
--
--   If $F\subseteq V(G)$ is connected, disjoint from $X_0\cup X_1\cup Y$, and some vertex of $S$ and some vertex of $T$ each have a neighbour in $F$, then either some $J$-enlargement has a nondegenerate appearance in $G$, or $G$ admits a balanced skew partition.
--
--   Together with claim (1) this shows that $X_0\cup X_1\cup Y$ separates the interior of $R_{c_1c_2}$ from the rest of $L(H)$, which yields the skew partition of 7.5.
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Ann. Math. 164 (2006), §7, proof of 7.5, pp. 94–98

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_3d.hex_0e.Def_SPGT_S58f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S58

theorem crst_7_5_claim2 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (Y : Set V) (hYne : Y.Nonempty) (R : W → W → List V) (hR : IsAppearance J G R)
    (c₁ c₂ : W) (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length)
    (hY : IsMaxDomSet J G R c₁ c₂ Y) (F : Set V) (hF : IsConnectedSet G F)
    (hFsep : ∀ f ∈ F, f ∉ sepSet J G R c₁ c₂ Y)
    (hFS : ∃ f ∈ F, ∃ s ∈ sideS J G R c₁ c₂ Y, G.Adj f s)
    (hFT : ∃ f ∈ F, ∃ t ∈ sideT J G R c₁ c₂ Y, G.Adj f t) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by sorry

end SPGT.S58
