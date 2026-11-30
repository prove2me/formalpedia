-- Prove2me | Theorems.hex_11.hex_53.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_card_isoMbe_lastRow
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.card_isoMbe_lastRow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:04:54.011174+00:00
-- url     : https://prove2.me/theorems/11538199-2fa8-515b-b6c3-f82565e3d634
-- title:
--   Theta Mbe0 GWork: card iso Mbe last Row
-- statement:
--   The Theta Mbe0 GWork construction uses the card iso Mbe last Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleB.lean#L112-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleB.lean#L112-L129

import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB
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
variable {R : Type} [CommRing R] {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.card_isoMbe_lastRow (Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (δ δi : R) (hδ : δ * δi = 1) :
    Nat.card (IsoMbe Z₁ Z₂) = Nat.card (IsoMbe (dlast r δ * Z₁) (dlast r δ * Z₂)) := by sorry
