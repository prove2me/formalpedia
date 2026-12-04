-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.thmPActualCpt_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:08:35.336153+00:00
-- url     : https://prove2.me/submissions/7073a13a-4d25-4b86-99c2-f7283b95e701

import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_ed.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFAllOfTop
import Definitions.hex_15.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualOfAnalytic
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Theorems.hex_2e.hex_e1.Thm_Formalism_FourierDecayAlt_P5_HerC_stepFormCptAll_of_stepFormAll
import Theorems.hex_4d.hex_d7.Thm_Formalism_FourierDecayAlt_P5_HerC_thmPActualCpt_of_parts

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
namespace Formalism.FourierDecayAlt.P5.HerC
theorem _root_.solution (hT : HerCptTopAll) (hSF : StepFormAll) : ThmPActualCpt :=
  thmPActualCpt_of_parts hT (stepFormCptAll_of_stepFormAll hSF)
end Formalism.FourierDecayAlt.P5.HerC
