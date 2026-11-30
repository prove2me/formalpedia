-- Prove2me | Theorems.hex_08.hex_63.Thm_SPGT_S58_crst_5_8_claim4b
-- name    : SPGT.S58.crst_5_8_claim4b
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:53:19.281878+00:00
-- url     : https://prove2.me/theorems/08636ffa-975f-5a86-85ca-cbfc1084ccf8
-- title:
--   CRST 5.8 claim (4): $X_i\subseteq N_{v_i}$, $v_1,v_2$ adjacent (either orientation of $P$)
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph and $L(H)$ an appearance of $J$ in $G$ ($H$ a bipartite subdivision of $J$, $L(H)$ an induced subgraph of $G$). For a vertex $v$ of $J$ let $N_v=\delta_H(v)$, and for an edge $uv$ of $J$ let $R_{uv}$ be the path of $L(H)$ formed by the edges of the branch of $H$ between $u$ and $v$. Let $P$ be an induced path $p_1\text{-}\cdots\text{-}p_n$ of $G$ with $n\ge 2$ and $V(P)\cap V(L(H))=\emptyset$, no vertex of which is major with respect to $L(H)$, such that the set $X$ of attachments of $V(P)$ in $L(H)$ is not local. Let $X_1$ be the set of attachments of $\{p_1,\dots,p_{n-1}\}$ and $X_2$ that of $\{p_2,\dots,p_n\}$ in $L(H)$. Suppose there are adjacent vertices $v_1,v_2$ of $J$ with $X_i\subseteq N_{v_i}$ for $i=1,2$. Then the conclusion of 5.8 holds for $P$ in one of its two orientations: statement 1 or one of 2(a)–2(d) of CRST 5.8 holds either with $(p_1,p_2)$ there equal to $(p_1,p_n)$, or with $(p_1,p_2)$ there equal to $(p_n,p_1)$.
--
--   This is one of the cases (2)–(7) in the proof of CRST 5.8, where $P$ arises as a minimal connected set $F$ whose attachments are not local.
--
--   **Formalization Note.** The source treats $P$ as unoriented; the case where $p_1$ has no neighbour in $N_{v_1}$ other than the end $r_1$ of $R_{v_1v_2}$ is handled in the source by statement (2) applied with the roles of the two ends exchanged, and then statement 2(a) holds only for the reversed path. The earlier version `crst_5_8_claim4`, which asserts the outcome for the orientation $(p_1,p_n)$ only, is false in that case. The appearance is encoded by its rungs (`IsAppearance`); the outcome is the definition `Outcome58` of `SPGT_S58d`; $X_1, X_2$ are `attachments` of the vertex sets of `P.dropLast` and `P.tail`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 83-84, proof of 5.8, statement (4)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_5_8_claim4b {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (P : List V)
    (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hnm : ∀ z ∈ P, ¬ IsMajor J G (appS R) (appN J R) z)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P} (appVerts J R)))
    (v₁ v₂ : W) (hadj : J.Adj v₁ v₂) (h₁ : attachments G {z | z ∈ P.dropLast} (appVerts J R) ⊆ appN J R v₁)
    (h₂ : attachments G {z | z ∈ P.tail} (appVerts J R) ⊆ appN J R v₂) :
    Outcome58 J G R P ∨ Outcome58 J G R P.reverse := by sorry

end SPGT.S58
