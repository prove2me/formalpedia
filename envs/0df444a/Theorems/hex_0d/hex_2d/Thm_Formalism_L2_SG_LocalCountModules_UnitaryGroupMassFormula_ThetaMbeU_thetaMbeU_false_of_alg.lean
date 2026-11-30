-- Prove2me | Theorems.hex_0d.hex_2d.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_thetaMbeU_false_of_alg
-- name    : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.thetaMbeU_false_of_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:34:28.111401+00:00
-- url     : https://prove2.me/theorems/0d2d10c3-05b5-548b-b09f-39074df66e6e
-- title:
--   Theta Mbe U: theta Mbe U false of alg
-- statement:
--   The Theta Mbe U construction uses the theta Mbe U false of alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryThetaVanishing/ThetaMbeUFalseOfAlg.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryThetaVanishing/ThetaMbeUFalseOfAlg.lean#L5-L8

import Definitions.hex_33.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_CoordUHolds
import Definitions.hex_fb.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_ThetaMbeUFalseOfAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU

theorem Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.thetaMbeU_false_of_alg (h2 : AlgAll) {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Formalism.MainNotions.S.Loc.Model F E) (r n : ℕ) : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.ThetaMbeU M r n false := by sorry
