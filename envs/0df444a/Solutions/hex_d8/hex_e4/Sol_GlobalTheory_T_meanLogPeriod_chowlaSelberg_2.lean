-- Prove2me | solution 2 for GlobalTheory.T.meanLogPeriod_chowlaSelberg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T23:25:36.644487+00:00
-- url     : https://prove2.me/submissions/f30aa4ac-3a12-42d0-be25-d10e02e2f7af

import Mathlib
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogPeriodChowlaSelberg
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_3e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogPeriodChowlaSelbergStatement
import Theorems.hex_00.hex_bc.Thm_GlobalTheory_MeanPeriodClosed_meanPeriod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.MeanPeriodLogarithms.MeanPeriod := by
  first | exact @GlobalTheory.MeanPeriodClosed.meanPeriod | exact GlobalTheory.MeanPeriodClosed.meanPeriod | (intros; apply GlobalTheory.MeanPeriodClosed.meanPeriod <;> assumption)
end _root_.GlobalTheory.T
