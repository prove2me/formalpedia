-- Prove2me | Theorems.hex_21.hex_24.Thm_GlobalTheory_FamilyNormRational_one_mem_nRat
-- name    : GlobalTheory.FamilyNormRational.one_mem_nRat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:10:26.814406+00:00
-- url     : https://prove2.me/theorems/2124fad0-bc69-53d4-96b9-c1187c2cd167
-- title:
--   Family Norm Rational: one mem n Rat
-- statement:
--   The Family Norm Rational construction uses the one mem n Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FamilyGroupSumFactorsRowWeightAmplitudeProof.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FamilyGroupSumFactorsRowWeightAmplitudeProof.lean#L47-L48

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_52.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstT
import Definitions.hex_f0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalAmplitudeEqLocalAmplitudesStatement
import Definitions.hex_2e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowDoubleCosetSumNormSqBoundStatement
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagTermInvariantsConstOnRationalDoubleCosetStatement
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalIntegralsTermsOneDoubleCosetStatement
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalCoordinatesRationalFlagPairStatement
import Definitions.hex_20.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermMovesToBaseFramesUpToUnitriangularStatement
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubleCosetEqIffIsometryUnipotentTranslateStatement
import Definitions.hex_82.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowTermAmplitudeEqMassMulPhaseStatement
import Definitions.hex_29.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScaleNormalisedLocalReadingStatement
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPairStatement
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsAtPointOfRelevantTermRelevantFiniteStatement
import Definitions.hex_e5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericFamilyClassesDetermineRowsStatement
import Definitions.hex_3d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyGroupSumFactorsRowWeightAmplitudeProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.FamDefs Formalism.MainNotions.S.LocNG GlobalTheory.HL GlobalTheory.LocOver GlobalTheory.SnFam
open GlobalTheory GlobalTheory.FamilyNormRational
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.FamilyNormRational.one_mem_nRat {D : D7} {T : D.host.E} (F : LFlag (VS D) D.R.rS T) : (1 : (VS D).V ≃ₗ[D.host.E] (VS D).V) ∈ NRat F := by sorry
