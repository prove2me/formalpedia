-- Prove2me | Theorems.hex_17.hex_42.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_locCnt0L_of_pair
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.locCnt0L_of_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:00:16.515882+00:00
-- url     : https://prove2.me/theorems/1742ddfc-15c0-5dd8-8536-938dcda35b28
-- title:
--   Loc Cnt0 LAlg: loc Cnt0 L of pair
-- statement:
--   The Loc Cnt0 LAlg construction uses the loc Cnt0 L of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/AlgDefs.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/AlgDefs.lean#L67-L69

import Definitions.hex_9c.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ThetaC
import Definitions.hex_aa.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_LamStarCMulVec
import Definitions.hex_b6.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LocCnt0LOfTheta
import Definitions.hex_2c.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.locCnt0L_of_pair (h1 : StepPair) (hi : StepInj) (h2 : StepAdj) :
    Formalism.L2.SG.LocalCountModules.LocCnt0L.LocCnt0L := by sorry
