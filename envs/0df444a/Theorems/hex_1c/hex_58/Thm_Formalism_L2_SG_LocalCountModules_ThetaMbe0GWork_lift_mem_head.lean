-- Prove2me | Theorems.hex_1c.hex_58.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_lift_mem_head
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_mem_head
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:26.333502+00:00
-- url     : https://prove2.me/theorems/1c588df7-d601-57f2-b831-dc4525da5639
-- title:
--   Theta Mbe0 GWork: lift mem head
-- statement:
--   The Theta Mbe0 GWork construction uses the lift mem head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/LiftMemHead.lean#L33-L41

import Definitions.hex_d0.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GSteps
import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lift_mem_head (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (v : Fin (r + 1) → R)
    (hv : v (Fin.last r) = 0) : Z.mulVec v ∈ headCols Z := by sorry
