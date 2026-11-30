-- Prove2me | Theorems.hex_3a.hex_fe.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamS_e__6389cf4d1e27
-- name    : P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamS_e__6389cf4d1e27
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:06:58.835537+00:00
-- url     : https://prove2.me/theorems/3afed55c-5f3b-5ae5-8bbc-7690b31053d5
-- title:
--   P2 M Formalism L2 SG Local Count Modules Unramified Pairing Algebraic lam S e  6389cf4d1e27: P2 M Formalism L2 SG Local Count Modules Unramified Pairing Algebraic lam S e  6389cf4d1e27
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Unramified Pairing Algebraic lam S e  6389cf4d1e27 construction uses the P2 M Formalism L2 SG Local Count Modules Unramified Pairing Algebraic lam S e  6389cf4d1e27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/LamSZero.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/LamSZero.lean#L22-L25

import Definitions.hex_d8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LamSMulVec
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_b0.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_LamSZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}

theorem P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamS_e__6389cf4d1e27 (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) :
    lamS O cj Z (Pi.single (Fin.last r) 1) = cj (kap O Z) := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«UnramifiedPairingAlgebraic».«lamS_e'» := P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamS_e__6389cf4d1e27
