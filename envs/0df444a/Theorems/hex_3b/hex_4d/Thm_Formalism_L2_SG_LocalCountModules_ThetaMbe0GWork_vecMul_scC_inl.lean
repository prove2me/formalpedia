-- Prove2me | Theorems.hex_3b.hex_4d.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_vecMul_scC_inl
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.vecMul_scC_inl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:54:13.250417+00:00
-- url     : https://prove2.me/theorems/3b4d6753-188b-5fd0-a269-93302db9832e
-- title:
--   Theta Mbe0 GWork: vec Mul sc C inl
-- statement:
--   The Theta Mbe0 GWork construction uses the vec Mul sc C inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/VecMulScCInr.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/VecMulScCInr.lean#L77-L81

import Definitions.hex_00.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_FGInvariant
import Definitions.hex_31.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_VecMulScCInr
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) (qi : E) {r : ℕ}
variable {O cj qi} {T T' α : E}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.vecMul_scC_inl (α β : E) (Y : Ix r → E) (b : Fin (r + 1)) :
    Matrix.vecMul Y ((scC r α β).map cj) (Sum.inl b) = Y (Sum.inl b) := by sorry
