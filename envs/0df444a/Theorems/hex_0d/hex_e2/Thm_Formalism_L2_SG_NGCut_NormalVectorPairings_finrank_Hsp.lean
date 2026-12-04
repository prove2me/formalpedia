-- Prove2me | Theorems.hex_0d.hex_e2.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_finrank_Hsp
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.finrank_Hsp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:52:23.82615+00:00
-- url     : https://prove2.me/theorems/0de2df39-4483-5ed9-aa94-f5a4d3e0b828
-- title:
--   Normal Vector Pairings: finrank Hsp
-- statement:
--   The Normal Vector Pairings construction uses the finrank Hsp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FvecMemAsp.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FvecMemAsp.lean#L57-L61

import Mathlib
import Definitions.hex_6d.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GflagSwap
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FvecMemAsp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix
open Formalism.MainNotions.S Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.finrank_Hsp (F : FlagG S r T) (F' : FlagG S r T') (hG : Gflag F F' ≠ 0) :
    finrank E (Hsp F F') + (2 * r + 2) = finrank E S.V := by sorry
