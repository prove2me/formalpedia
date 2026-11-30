-- Prove2me | Theorems.hex_18.hex_18.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_card_isoMbe_lastCol
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.card_isoMbe_lastCol
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:17:37.765649+00:00
-- url     : https://prove2.me/theorems/1818fada-7bb0-5396-ac69-7c689f2e968f
-- title:
--   Theta Mbe0 GWork: card iso Mbe last Col
-- statement:
--   The Theta Mbe0 GWork construction uses the card iso Mbe last Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleB.lean#L73-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScaleB.lean#L73-L88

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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.card_isoMbe_lastCol (Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (δ c : R) (hδ : IsUnit δ) :
    Nat.card (IsoMbe Z₁ Z₂) =
      Nat.card (IsoMbe (Z₁ * dlast r δ + Matrix.of fun a b => if a = Fin.last r ∧ b = Fin.last r then c else 0)
        (Z₂ * dlast r δ + Matrix.of fun a b => if a = Fin.last r ∧ b = Fin.last r then c else 0)) := by sorry
