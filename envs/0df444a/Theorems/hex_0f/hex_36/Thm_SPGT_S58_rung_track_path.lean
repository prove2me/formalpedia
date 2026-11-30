-- Prove2me | Theorems.hex_0f.hex_36.Thm_SPGT_S58_rung_track_path
-- name    : SPGT.S58.rung_track_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:16:03.862143+00:00
-- url     : https://prove2.me/theorems/0f36c540-182b-5da7-b37e-7979e4d2f9ee
-- title:
--   Rungs along a path of J concatenate to an induced path
-- statement:
--   Let $L(H)$ be an appearance of a graph $J$ in a graph $G$, given by the rungs $R_{uv}$ (the line graphs of the branches $B_{uv}$ of $H$, oriented from $u$ to $v$). Let $T=t_0t_1\cdots t_n$ ($n\ge1$) be a path of $J$: distinct vertices with consecutive ones adjacent. Then the concatenation
--   $$R_{t_0t_1}\,R_{t_1t_2}\cdots R_{t_{n-1}t_n}$$
--   is an induced path of $G$. It is the line graph of the path of $H$ obtained by following the branches $B_{t_0t_1},\dots,B_{t_{n-1}t_n}$.
--
--   This is a basic tool for building paths and holes inside an appearance. Examples are the hole through a cycle of $J$ in the proof of CRST 8.1, and the paths of $L(H)$ used in 5.7, 5.8 and 8.4.
--
--   **Formalization Note** The concatenation is written as the `flatMap` of the rung function over the list of consecutive pairs of $T$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 5, p. 75 (definition of an appearance L(H)); used implicitly throughout Sections 5-8 (e.g. proof of 8.1, p. 99)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem rung_track_path {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (hR : IsAppearance J G R) (T : List W) (h2 : 2 ≤ T.length) (hnd : T.Nodup)
    (hch : T.IsChain J.Adj) :
    IsInducedPath G ((T.zip T.tail).flatMap (fun e => R e.1 e.2)) := by sorry

end SPGT.S58
