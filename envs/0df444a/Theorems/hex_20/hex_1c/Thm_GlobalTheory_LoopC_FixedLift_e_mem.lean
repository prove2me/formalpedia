-- Prove2me | Theorems.hex_20.hex_1c.Thm_GlobalTheory_LoopC_FixedLift_e_mem
-- name    : GlobalTheory.LoopC.FixedLift.e_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:11:14.182737+00:00
-- url     : https://prove2.me/theorems/201ce161-dab8-59f8-bdf4-5d5cffb0d935
-- title:
--   Fixed Lift: e mem
-- statement:
--   The Fixed Lift construction uses the e mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardIntegralFramesFixedLiftLe.lean#L287-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardIntegralFramesFixedLiftLe.lean#L287-L292

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentralMapMemIntegralUnipotentFixingFrame
import Definitions.hex_c4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBoundStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectorsStatement
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesSameGramDifferBySkewSolutionStatement
import Definitions.hex_2d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MinorSmulEqRowSpaceOfCofVecOrth
import Definitions.hex_f2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XClassesDenom
import Definitions.hex_4b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeNormMulAbsNormSq
import Definitions.hex_2d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FixedLift
variable (D : D7)

theorem GlobalTheory.LoopC.FixedLift.e_mem {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) {Λ : LatV D} (h : IsRowLat D F0 Λ)
    (a : Fin D.R.rS) : F0.e a ∈ XLam Λ (lf D F0) := by sorry
