-- Prove2me | Theorems.hex_43.hex_71.Thm_GlobalTheory_SnFamGenAll_famGen
-- name    : GlobalTheory.SnFamGenAll.famGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:59:23.739853+00:00
-- url     : https://prove2.me/theorems/4371420a-ef6c-5d1b-bcf9-9d567783fb30
-- title:
--   Sn Fam Gen All: fam Gen
-- statement:
--   The Sn Fam Gen All construction uses the fam Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericScalarClassTermsFormFamily.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericScalarClassTermsFormFamily.lean#L12-L25

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_e4.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericTermsScalarClassesFormFamilyStatement
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOneScalarPairSymmetricStatement
import Definitions.hex_d5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarCorankOnePairsTransStatement
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericScalarClassTermsFormFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SnFamGenAll

theorem GlobalTheory.SnFamGenAll.famGen : GlobalTheory.SnFam.FamGen := by sorry
