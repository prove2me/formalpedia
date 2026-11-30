-- Prove2me | Theorems.hex_02.hex_23.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_e
-- name    : Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.lamS_e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:57:39.39831+00:00
-- url     : https://prove2.me/theorems/02232acd-4dd9-5ab3-9477-f9ee4328d2bd
-- title:
--   Loc Cnt0 LAlg: lam S e
-- statement:
--   The Loc Cnt0 LAlg construction uses the lam S e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/LamSMulVec.lean#L108-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/LamSMulVec.lean#L108-L116

import Definitions.hex_b8.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_DetSmulMk
import Definitions.hex_d8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LamSMulVec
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

theorem Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.lamS_e (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
    (hκ : (Z.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0) :
    lamS O cj Z (Pi.single (Fin.last r) 1) = 0 := by sorry
