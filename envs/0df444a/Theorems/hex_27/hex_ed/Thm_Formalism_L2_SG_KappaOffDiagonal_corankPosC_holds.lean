-- Prove2me | Theorems.hex_27.hex_ed.Thm_Formalism_L2_SG_KappaOffDiagonal_corankPosC_holds
-- name    : Formalism.L2.SG.KappaOffDiagonal.corankPosC_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:38.000241+00:00
-- url     : https://prove2.me/theorems/27ed020c-4e54-5191-89c6-8e571eb323a7
-- title:
--   Kappa Off Diagonal: corank Pos C holds
-- statement:
--   The Kappa Off Diagonal construction uses the corank Pos C holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KloostermanDiagonalOfConditions.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KloostermanDiagonalOfConditions.lean#L18-L19

import Mathlib
import Definitions.hex_3a.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairsDegCutCOfSteps
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_ad.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GrowthOfBasic
import Definitions.hex_dc.hex_6e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDimensionFormula
import Definitions.hex_12.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanDiagonalOfConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.Full Formalism.L2.SG.KappaOffDiagonal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal

theorem Formalism.L2.SG.KappaOffDiagonal.corankPosC_holds : Formalism.L2.SG.RowsConc.CorankPosC := by sorry
