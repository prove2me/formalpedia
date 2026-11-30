-- Prove2me | Theorems.hex_48.hex_a8.Thm_SPGT_Tools_lemma_2_2
-- name    : SPGT.Tools.lemma_2_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:28.437306+00:00
-- url     : https://prove2.me/theorems/48a8d45e-da4a-4159-8a3f-f64ad85a0692
-- title:
--   CRST 2.2
-- statement:
--   Let $G$ be a Berge graph and let $X\subseteq V(G)$ be anticonnected (i.e. $\overline G|X$ is connected; the empty set counts as anticonnected). Let $P$ be a path in $G\setminus X$ of odd length whose ends are $X$-complete and with no $X$-complete edge. Then every $X$-complete vertex of $G$ has a neighbour in the interior $P^*$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 60, 2.2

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

theorem lemma_2_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P) (hPX : ∀ v ∈ P, v ∉ X)
    (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u) (hw : P.getLast? = some w)
    (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X) (hno : ¬ HasCompleteEdge G X P)
    (v : V) (hv : IsCompleteTo G v X) : ∃ p ∈ Interior P, G.Adj v p := by sorry

end SPGT.Tools
