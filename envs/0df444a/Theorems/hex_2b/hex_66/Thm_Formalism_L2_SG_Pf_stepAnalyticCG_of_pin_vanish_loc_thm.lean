-- Prove2me | Theorems.hex_2b.hex_66.Thm_Formalism_L2_SG_Pf_stepAnalyticCG_of_pin_vanish_loc_thm
-- name    : Formalism.L2.SG.Pf.stepAnalyticCG_of_pin_vanish_loc_thm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:30:25.587233+00:00
-- url     : https://prove2.me/theorems/2b6687de-0c30-5f6c-a463-31ac2f7f9023
-- title:
--   Pf: step Analytic CG of pin vanish loc thm
-- statement:
--   The Pf construction uses the step Analytic CG of pin vanish loc thm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqAna.lean#L175-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqAna.lean#L175-L202

import Mathlib
import Definitions.hex_03.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqSteps
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_19.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqAna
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
  Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqAna

theorem Formalism.L2.SG.Pf.stepAnalyticCG_of_pin_vanish_loc_thm (hE : StepPinExists) (hV : StepTermVanishG) (hL : StepLocGenPinnedG)
    (hB : StepThmBPinnedG) : StepAnalyticCG := by sorry
