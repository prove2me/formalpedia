-- Prove2me | Theorems.hex_30.hex_c5.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_fG_eq
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.fG_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:31:29.890963+00:00
-- url     : https://prove2.me/theorems/30c57972-76cc-56e3-966c-a47579f3083e
-- title:
--   Theta Mbe0 GWork: f G eq
-- statement:
--   The Theta Mbe0 GWork construction uses the f G eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/FGInvariant.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/FGInvariant.lean#L44-L48

import Definitions.hex_37.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScCMulInv
import Definitions.hex_00.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_FGInvariant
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
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.fG_eq (G : Matrix (Ix r) (Ix r) E) (Y W : Ix r → E) :
    fG cj G Y W = Matrix.vecMul Y G⁻¹ ⬝ᵥ (fun j => cj (W j)) := by sorry
