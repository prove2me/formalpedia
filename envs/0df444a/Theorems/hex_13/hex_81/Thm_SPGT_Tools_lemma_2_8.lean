-- Prove2me | Theorems.hex_13.hex_81.Thm_SPGT_Tools_lemma_2_8
-- name    : SPGT.Tools.lemma_2_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:40.62713+00:00
-- url     : https://prove2.me/theorems/138154a7-f245-41c4-ac76-7bbd38a459c3
-- title:
--   CRST 2.8: linking an anticonnected set onto a triangle
-- statement:
--   Let $G$ be a Berge graph and let $X\subseteq V(G)$ be anticonnected (i.e. $\overline G|X$ is connected; the empty set counts as anticonnected). Suppose $X$ is linked onto a triangle $\{a_1,a_2,a_3\}$ via pairwise disjoint paths $P_1,P_2,P_3$ disjoint from $X$, where $P_i$ runs from $a_i$ to $b_i$, the only edge between $P_i$ and $P_j$ is $a_ia_j$, and $b_i$ is the unique $X$-complete vertex of $P_i$. Then either at least two of the $P_i$ have length $0$, or one of them (say $P_3$) has length $0$ and the other two have length $1$, and in that case every $X$-complete vertex of $G$ is adjacent to $a_1$ or $a_2$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 62, 2.8 (paths assumed disjoint from $X$)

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

theorem lemma_2_8 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V) (hX : IsConnectedSet Gᶜ X)
    (a b : Fin 3 → V) (P : Fin 3 → List V) (hP : ∀ i, IsInducedPath G (P i))
    (ha : ∀ i, (P i).head? = some (a i)) (hb : ∀ i, (P i).getLast? = some (b i))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j)
    (hedge : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, (G.Adj x y ↔ x = a i ∧ y = a j))
    (hPX : ∀ i, ∀ x ∈ P i, x ∉ X)
    (hbX : ∀ i, ∀ x ∈ P i, (IsCompleteTo G x X ↔ x = b i)) :
    (∃ i j, i ≠ j ∧ (P i).length = 1 ∧ (P j).length = 1) ∨
      (∃ k i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (P k).length = 1 ∧ (P i).length = 2 ∧ (P j).length = 2 ∧
        ∀ v, IsCompleteTo G v X → G.Adj v (a i) ∨ G.Adj v (a j)) := by sorry

end SPGT.Tools
