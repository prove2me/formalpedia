-- Prove2me | Theorems.hex_11.hex_4d.Thm_SPGT_Tools_lemma_4_1
-- name    : SPGT.Tools.lemma_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:34.884535+00:00
-- url     : https://prove2.me/theorems/114d914f-3d02-5377-920d-96813fb4dcdb
-- title:
--   CRST 4.1
-- statement:
--   Let $G$ be Berge and let $(A,B)$ be a skew partition of $G$ such that some component of $A$ or some anticomponent of $B$ has only one vertex. Then $G$ admits a balanced skew partition.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 68, 4.1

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

theorem lemma_4_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V) (hAB : IsSkewPartition G A B)
    (h1 : (∃ a, IsComponentOf G A {a}) ∨ (∃ b, IsComponentOf Gᶜ B {b})) :
    AdmitsBalancedSkewPartition G := by sorry

end SPGT.Tools
