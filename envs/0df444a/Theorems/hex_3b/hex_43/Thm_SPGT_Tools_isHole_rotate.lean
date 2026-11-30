-- Prove2me | Theorems.hex_3b.hex_43.Thm_SPGT_Tools_isHole_rotate
-- name    : SPGT.Tools.isHole_rotate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:32.116979+00:00
-- url     : https://prove2.me/theorems/3b43cbbe-002f-5979-9f60-6c9985294f40
-- title:
--   Rotating the listing of a hole
-- statement:
--   If $c_0,c_1,\dots,c_{m-1}$ lists a hole of $G$ in cyclic order, then so does every cyclic rotation $c_k,\dots,c_{m-1},c_0,\dots,c_{k-1}$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 51 (definition of hole)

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

theorem isHole_rotate {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : List V) (k : ℕ) (h : IsHole G c) :
    IsHole G (c.rotate k) := by sorry

end SPGT.Tools
