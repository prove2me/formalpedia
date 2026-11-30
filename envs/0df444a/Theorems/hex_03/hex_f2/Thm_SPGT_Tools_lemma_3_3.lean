-- Prove2me | Theorems.hex_03.hex_f2.Thm_SPGT_Tools_lemma_3_3
-- name    : SPGT.Tools.lemma_3_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:36.12298+00:00
-- url     : https://prove2.me/theorems/03f22552-f9ab-5d25-89d6-680f333c7ecd
-- title:
--   CRST 3.3: a hole meeting an antipath
-- statement:
--   Let $G$ be Berge, let $C=p_1\cdots p_m$ be a hole of length $\ge 6$, and let $Q=p_1$-$q_1$-$\cdots$-$q_n$-$p_2$ be an antipath of even length $\ge 4$. Let $z$ be complete to $V(Q)$ with no neighbours among $p_3,\dots,p_m$. Then at most one vertex of $\{p_3,\dots,p_m\}$ is complete to $\{q_1,\dots,q_{n-1}\}$ or to $\{q_2,\dots,q_n\}$, and any such vertex is $p_3$ or $p_m$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 67, 3.3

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

theorem lemma_3_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (C Q : List V) (hC : IsHole G C)
    (h6 : 6 ≤ C.length) (p1 p2 : V) (hp1 : C[0]? = some p1) (hp2 : C[1]? = some p2)
    (hQ : IsInducedPath Gᶜ (p1 :: (Q ++ [p2]))) (hQe : Odd Q.length) (hQ3 : 3 ≤ Q.length)
    (z : V) (hz : ∀ v ∈ p1 :: (Q ++ [p2]), G.Adj z v)
    (hzC : ∀ i v, 2 ≤ i → C[i]? = some v → ¬ G.Adj z v) :
    let S : Set V := {v | (∃ i, 2 ≤ i ∧ C[i]? = some v) ∧
      ((∀ q ∈ Q.dropLast, G.Adj v q) ∨ (∀ q ∈ Q.tail, G.Adj v q))}
    S.Subsingleton ∧ ∀ v ∈ S, C[2]? = some v ∨ C.getLast? = some v := by sorry

end SPGT.Tools
