-- Prove2me | Theorems.hex_2e.hex_e1.Thm_Formalism_FourierDecayAlt_P5_HerC_stepFormCptAll_of_stepFormAll
-- name    : Formalism.FourierDecayAlt.P5.HerC.stepFormCptAll_of_stepFormAll
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:03:56.555482+00:00
-- url     : https://prove2.me/theorems/2ee15828-961b-5415-9622-0c7ee46a1dcd
-- title:
--   Her C: step Form Cpt All of step Form All
-- statement:
--   The Her C construction uses the step Form Cpt All of step Form All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StepFormCptAllOfStepFormAll.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StepFormCptAllOfStepFormAll.lean#L78-L84

import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_ed.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFAllOfTop
import Definitions.hex_15.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualOfAnalytic
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB

theorem Formalism.FourierDecayAlt.P5.HerC.stepFormCptAll_of_stepFormAll (h : StepFormAll) : StepFormCptAll := by sorry
