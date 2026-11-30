-- Prove2me | Theorems.hex_14.hex_63.Thm_SPGT_crst_17_2
-- name    : SPGT.crst_17_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:37:56.771626+00:00
-- url     : https://prove2.me/theorems/146340d2-f002-54c1-82bc-04cbcb0b2e2b
-- title:
--   CRST 17.2: an extension of the Roussel–Rubio lemma
-- statement:
--   Let $G\in F_7$ and let $F,Y\subseteq V(G)$ be disjoint, with $F$ connected and $Y$ anticonnected. Let $a_0,b_0\in V(G)\setminus(F\cup Y)$ and $a,b\in F$ be such that $a$-$a_0$-$b_0$-$b$ is an induced path. Suppose that $a_0,b_0$ are $Y$-complete, $a,b$ are not $Y$-complete, the only neighbour of $a_0$ in $F$ is $a$ and the only neighbour of $b_0$ in $F$ is $b$, and $F\setminus\{a\}$ and $F\setminus\{b\}$ are both connected. Then either some vertex of $Y$ has no neighbour in $F$, or there are nonadjacent $y_1,y_2\in Y$ such that $a$ is the only neighbour of $y_1$ in $F$ and $b$ is the only neighbour of $y_2$ in $F$.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 175, Theorem 17.2

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace SPGT

theorem crst_17_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F7 G) (F Y : Set V) (hFY : Disjoint F Y) (hFc : IsConnectedSet G F)
    (hYc : IsConnectedSet Gᶜ Y) (a0 b0 a b : V) (ha0 : a0 ∉ F ∧ a0 ∉ Y)
    (hb0 : b0 ∉ F ∧ b0 ∉ Y) (haF : a ∈ F) (hbF : b ∈ F) (hpath : IsInducedPath G [a, a0, b0, b])
    (ha0Y : IsCompleteTo G a0 Y) (hb0Y : IsCompleteTo G b0 Y) (haY : ¬ IsCompleteTo G a Y)
    (hbY : ¬ IsCompleteTo G b Y) (ha0F : ∀ f ∈ F, G.Adj a0 f ↔ f = a)
    (hb0F : ∀ f ∈ F, G.Adj b0 f ↔ f = b) (hFa : IsConnectedSet G (F \ {a}))
    (hFb : IsConnectedSet G (F \ {b})) :
    (∃ y ∈ Y, ∀ f ∈ F, ¬ G.Adj y f) ∨
      ∃ y1 ∈ Y, ∃ y2 ∈ Y, ¬ G.Adj y1 y2 ∧ (∀ f ∈ F, G.Adj y1 f ↔ f = a) ∧
        (∀ f ∈ F, G.Adj y2 f ↔ f = b) := by sorry

end SPGT
