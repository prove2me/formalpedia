-- Prove2me | Theorems.hex_21.hex_7b.Thm_Formalism_L2_SG_KappaOffDiagonal_kloostermanDiagonal_of_conditions
-- name    : Formalism.L2.SG.KappaOffDiagonal.kloostermanDiagonal_of_conditions
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:29:48.39055+00:00
-- url     : https://prove2.me/theorems/217b52d0-11a5-53bb-9b48-87e55c1b2e3f
-- title:
--   Kappa Off Diagonal: kloosterman Diagonal of conditions
-- statement:
--   The Kappa Off Diagonal construction uses the kloosterman Diagonal of conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KloostermanDiagonalOfConditions.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KloostermanDiagonalOfConditions.lean#L26-L30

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

theorem Formalism.L2.SG.KappaOffDiagonal.kloostermanDiagonal_of_conditions (hFold : FoldOKC) (hOI : OOIntAllC) (hIV : IrrVecC) (hJP : JPosC) (hTy : TypeC) (hDl : DelC)
    (hDim : DimFormC) (hN : Formalism.L2.SG.RowsConc.NormExpDegC) : Formalism.L2.SG.RowsConc.KppDiagC := by sorry
