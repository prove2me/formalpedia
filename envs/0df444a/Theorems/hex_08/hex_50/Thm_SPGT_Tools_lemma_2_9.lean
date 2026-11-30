-- Prove2me | Theorems.hex_08.hex_50.Thm_SPGT_Tools_lemma_2_9
-- name    : SPGT.Tools.lemma_2_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:34.909497+00:00
-- url     : https://prove2.me/theorems/0850fbc2-20da-5011-abc1-570ea75d17f2
-- title:
--   CRST 2.9
-- statement:
--   Let $G$ be Berge and let $X,Y$ be disjoint nonempty anticonnected sets, complete to each other. Let $P=p_1\cdots p_n$ be a path in $G\setminus(X\cup Y)$ of even positive length such that $p_1$ is the unique $X$-complete vertex of $P$ and $p_n$ is the unique $Y$-complete vertex of $P$. Then either
--
--   1. $P$ has length $\ge 4$ and $x_1$-$p_2$-$\cdots$-$p_n$-$x_2$ is a path for some nonadjacent $x_1,x_2\in X$, or
--   2. $P$ has length $\ge 4$ and $y_1$-$p_1$-$\cdots$-$p_{n-1}$-$y_2$ is a path for some nonadjacent $y_1,y_2\in Y$, or
--   3. $P$ has length $2$, and there are an antipath $Q$ between $p_2,p_3$ with interior in $X$ and an antipath $R$ between $p_1,p_2$ with interior in $Y$, exactly one of which has odd length.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 63, 2.9

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.Tools

theorem lemma_2_9 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X Y : Set V) (hXY : Disjoint X Y)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hX : IsConnectedSet Gᶜ X) (hY : IsConnectedSet Gᶜ Y)
    (hXYc : ∀ x ∈ X, IsCompleteTo G x Y) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (heven : Even (P.length - 1)) (hpos : 2 ≤ P.length)
    (p1 pn : V) (h1 : P.head? = some p1) (hn : P.getLast? = some pn)
    (hXc : ∀ v ∈ P, IsCompleteTo G v X ↔ v = p1) (hYc : ∀ v ∈ P, IsCompleteTo G v Y ↔ v = pn) :
    (5 ≤ P.length ∧ ∃ x1 ∈ X, ∃ x2 ∈ X, ¬ G.Adj x1 x2 ∧ IsInducedPath G (x1 :: (P.tail ++ [x2]))) ∨
      (5 ≤ P.length ∧ ∃ y1 ∈ Y, ∃ y2 ∈ Y, ¬ G.Adj y1 y2 ∧
        IsInducedPath G (y1 :: (P.dropLast ++ [y2]))) ∨
      (P.length = 3 ∧ ∃ Q R p2, P[1]? = some p2 ∧ IsPathVia Gᶜ Q p2 pn X ∧ IsPathVia Gᶜ R p1 p2 Y ∧
        (Odd (Q.length - 1) ↔ ¬ Odd (R.length - 1))) := by sorry

end SPGT.Tools
