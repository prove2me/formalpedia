-- Prove2me | Theorems.hex_1a.hex_fb.Thm_SPGT_Tools_lemma_2_7_1
-- name    : SPGT.Tools.lemma_2_7_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:32.953446+00:00
-- url     : https://prove2.me/theorems/1afbdd7f-60e5-59d4-aec5-7a1f46c9b009
-- title:
--   CRST 2.7.1
-- statement:
--   Let $(A,B)$ be a balanced pair of disjoint sets in a Berge graph $G$, and let $C\subseteq V(G)\setminus(A\cup B)$. If $A$ is connected, every vertex of $B$ has a neighbour in $A$, and $A$ is anticomplete to $C$, then $(C,B)$ is balanced.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 62, 2.7(1)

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

theorem lemma_2_7_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (A B C : Set V) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hbal : IsBalanced G A B)
    (hA : IsConnectedSet G A) (hBA : ∀ b ∈ B, ∃ a ∈ A, G.Adj b a)
    (hAC' : ∀ a ∈ A, IsAnticompleteTo G a C) : IsBalanced G C B := by sorry

end SPGT.Tools
