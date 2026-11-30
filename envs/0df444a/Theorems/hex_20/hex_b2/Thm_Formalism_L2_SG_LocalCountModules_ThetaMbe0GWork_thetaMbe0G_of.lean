-- Prove2me | Theorems.hex_20.hex_b2.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_thetaMbe0G_of
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thetaMbe0G_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:39:31.580136+00:00
-- url     : https://prove2.me/theorems/20b2c1e1-5756-510e-a9e4-dbc8d5ac414e
-- title:
--   Theta Mbe0 GWork: theta Mbe0 G of
-- statement:
--   The Theta Mbe0 GWork construction uses the theta Mbe0 G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/Development.lean#L54-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/Development.lean#L54-L91

import Definitions.hex_8d.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaGC
import Definitions.hex_e7.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thetaMbe0G_of (h0 : DetG) (h1 : CoordG) (h2 : SplitIsometryCountVanishes) (M : Model F E) (r n : ℕ) :
    ThetaMbe0 M r n true := by sorry
