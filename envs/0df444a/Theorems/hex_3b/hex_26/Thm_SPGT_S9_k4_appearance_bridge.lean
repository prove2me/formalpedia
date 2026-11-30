-- Prove2me | Theorems.hex_3b.hex_26.Thm_SPGT_S9_k4_appearance_bridge
-- name    : SPGT.S9.k4_appearance_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:04.581431+00:00
-- url     : https://prove2.me/theorems/3b2602f2-9b7f-510c-8638-ab04c3576ef7
-- title:
--   Two formalizations of appearances of $K_4$ agree
-- statement:
--   Let $G$ be a finite graph. An *appearance* of $K_4$ in $G$ is an induced subgraph of $G$ isomorphic to the line graph $L(H)$ of a bipartite subdivision $H$ of $K_4$; it is *degenerate* if the four branch vertices of $H$ can be ordered $a_1,a_2,a_3,a_4$ so that the paths of $H$ between $a_1a_2$, $a_2a_3$, $a_3a_4$, $a_4a_1$ all have length one (so that $L(H)$ is the line graph of a subdivision of $K_4$ in which a 4-cycle of branch vertices is preserved). The statement asserts:
--
--   1. every nondegenerate appearance of $K_4$ in $G$ in the sense of the mission's `LineGraph` vocabulary yields a nondegenerate appearance of $K_4$ in $G$ in the sense of `SPGT_Core`;
--   2. every appearance of $K_4$ in $G$ in the sense of `SPGT_Core` yields an appearance of $K_4$ in $G$ in the sense of the mission's `LineGraph` vocabulary.
--
--   This is a bookkeeping bridge between the two equivalent formalizations of the notion of appearance (CRST, Section 5) used across the mission.
--
--   **Formalization Note.** `SPGT.AppearsK4`/`SPGT.AppearsK4Nondegenerate` describe the subdivision by four branch vertices and six internally disjoint paths, while `StrongPerfectGraph.LineGraph.Appears`/`HasNondegenerateAppearance` use an injection of $K_4$ into a bipartite graph together with a path for each edge.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, Section 5 (definition of appearance, p. 82) and Section 9 (p. 116)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

namespace SPGT.S9

theorem k4_appearance_bridge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G → SPGT.AppearsK4Nondegenerate G) ∧
      (SPGT.AppearsK4 G → Appears (⊤ : SimpleGraph (Fin 4)) G) := by sorry

end SPGT.S9
