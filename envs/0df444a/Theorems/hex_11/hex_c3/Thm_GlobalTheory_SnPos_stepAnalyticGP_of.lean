-- Prove2me | Theorems.hex_11.hex_c3.Thm_GlobalTheory_SnPos_stepAnalyticGP_of
-- name    : GlobalTheory.SnPos.stepAnalyticGP_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:59:09.274951+00:00
-- url     : https://prove2.me/theorems/11c3cd53-6df4-5cb9-86fe-80b68446ed89
-- title:
--   Sn Pos: step Analytic GP of
-- statement:
--   The Sn Pos construction uses the step Analytic GP of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnalyticGenericBoundOfChoiceStepPositive.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnalyticGenericBoundOfChoiceStepPositive.lean#L15-L31

import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_91.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqWire
import Definitions.hex_3e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnalyticGenericBoundOfChoiceStepPositive
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna GlobalTheory.SnPos
open GlobalTheory GlobalTheory.SnPos
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SnPos.stepAnalyticGP_of (hTi : TieOfCtx) (hB : StepChoiceConstantsC) (hA : StepAnalyticCGP) : StepAnalyticGP := by sorry
