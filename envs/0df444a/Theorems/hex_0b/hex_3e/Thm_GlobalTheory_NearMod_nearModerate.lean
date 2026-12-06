-- Prove2me | Theorems.hex_0b.hex_3e.Thm_GlobalTheory_NearMod_nearModerate
-- name    : GlobalTheory.NearMod.nearModerate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:16.672603+00:00
-- url     : https://prove2.me/theorems/0b3e8a45-6f72-5ec3-839b-0d818537c359
-- title:
--   Near Mod: near Moderate
-- statement:
--   The Near Mod construction uses the near Moderate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneTypeArith.lean#L57-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneTypeArith.lean#L57-L157

import Mathlib
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_PointwiseKernelBound
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_NearNonzeroTerms
import Definitions.hex_44.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ModerateLogFactorAbsorbed
import Definitions.hex_59.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizeIntegralsAndCardCompositions
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralLeSumTypes
import Definitions.hex_13.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTermsModeratePointsOneTypeBoundStatement
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneTypeArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.NearMod

theorem GlobalTheory.NearMod.nearModerate : GlobalTheory.FlagMeas.FlagMeasureBound → GlobalTheory.FlagMeas.ConstantBound → GlobalTheory.Dec.NearUnip →
    GlobalTheory.Deep.PtBound → GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.NearModerate := by sorry
