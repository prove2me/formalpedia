-- Prove2me | Theorems.hex_07.hex_17.Thm_SPGT_Tools_isBerge_of_embedding
-- name    : SPGT.Tools.isBerge_of_embedding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:31.856722+00:00
-- url     : https://prove2.me/theorems/0717e154-207e-5b8f-b5e9-a752fbc283f8
-- title:
--   Induced subgraphs of Berge graphs are Berge
-- statement:
--   If $H$ is isomorphic to an induced subgraph of a Berge graph $G$ (an induced embedding $H\hookrightarrow G$), then $H$ is Berge.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 51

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

theorem isBerge_of_embedding {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {W : Type*} (H : SimpleGraph W)
    (f : H ↪g G) (hG : IsBerge G) : IsBerge H := by sorry

end SPGT.Tools
