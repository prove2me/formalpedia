-- Prove2me | Theorems.hex_0d.hex_63.Thm_SPGT_S58_lemma_6_1_even_claim9
-- name    : SPGT.S58.lemma_6_1_even_claim9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:55.289666+00:00
-- url     : https://prove2.me/theorems/0d63d12c-0250-4958-bca9-254d17366711
-- title:
--   CRST 6.1, claim (9): $W$-complete edges meet a penultimate vertex of an even track
-- statement:
--   Throughout, $G$ is a Berge graph, $J$ is a 3-connected graph and $L(H)$ is an appearance of $J$ in $G$ (given by rungs $R_{uv}$, so that the edges of the bipartite subdivision $H$ of $J$ are the vertices of $L(H)$). The set $Y$ is the vertex set of an induced path $Q$ of $\overline G$ (an antipath of $G$) with ends $y_1$ (first) and $y_2$ (last) and at least two vertices; every $y\in Y$ is major. Let $X$ be the set of $Y$-complete vertices of $L(H)$ and, for $i=1,2$, let $X\cup X_i$ be the set of $(Y\setminus\{y_i\})$-complete vertices of $L(H)$; we assume $X\cup X_1$ and $X\cup X_2$ both saturate $L(H)$, and that $Q$ has an even number of edges.
--
--   Let $Z$ be one of $Y$, $Y\setminus\{y_1\}$, $Y\setminus\{y_2\}$, and let $W$ be the set of $Z$-complete vertices of $L(H)$ (so $W\in\{X, X\cup X_2, X\cup X_1\}$). Let $P=p_1\cdots p_m$ be an induced path of $G$ with all vertices in $L(H)$ (equivalently, $P=L(T)$ for a track $T$ of $H$), with $m\ge 4$ even (so $T$ is an even track of length $\ge 4$), whose two ends lie in $W$ and whose internal vertices do not. Then every $f\in W$ is incident in $H$ with a penultimate vertex of $T$; in terms of $G$:
--   $$f\in\{p_1,p_2\}\cup\bigl(N(p_1)\cap N(p_2)\bigr)\quad\text{or}\quad f\in\{p_{m-1},p_m\}\cup\bigl(N(p_{m-1})\cap N(p_m)\bigr).$$
--
--   This is claim (9) in the proof of CRST 6.1 (even case); it is the main tool used in the remaining claims (10)–(13).
--
--   **Formalization Note.** "$f$ is incident with the penultimate vertex $p_2$" is expressed as: $f$ equals or is adjacent to each of the first two vertices of $P$ (and symmetrically at the other end).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 89-90, proof of 6.1, claim (9)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_even_claim9 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ2 : 2 ≤ Q.length) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hS1 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}})
    (hS2 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}})
    (heven : Even (Q.length - 1))
    (Z : Set V) (hZ : Z = Y ∨ Z = {y | y ∈ Q.tail} ∨ Z = {y | y ∈ Q.dropLast})
    (P : List V) (hP : IsInducedPath G P) (hPa : ∀ x ∈ P, x ∈ appVerts J R) (hP4 : 4 ≤ P.length)
    (hPe : Even P.length) (hhd : ∀ x ∈ P.head?, IsCompleteTo G x Z)
    (hlt : ∀ x ∈ P.getLast?, IsCompleteTo G x Z) (hint : ∀ x ∈ P.tail.dropLast, ¬ IsCompleteTo G x Z)
    (f : V) (hf : f ∈ appVerts J R) (hfZ : IsCompleteTo G f Z) :
    (∀ x ∈ P.take 2, f = x ∨ G.Adj f x) ∨ (∀ x ∈ P.reverse.take 2, f = x ∨ G.Adj f x) := by sorry

end SPGT.S58
