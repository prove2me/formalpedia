-- Prove2me | solution 1 for GlobalTheory.T.jets_of_orthogonal_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:12:33.658237+00:00
-- url     : https://prove2.me/submissions/6476b29c-f4ad-43ec-90c2-a1e902686cc5

import Mathlib
import Definitions.hex_7f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetsOfOrthogonalSum
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_a2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetsOfOrthogonalSumStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ec.hex_7e.Thm_GlobalTheory_RowClaim_JetsAssembly_stepJets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RowClaim
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → SumOKK → StepJets := by
  first | exact @GlobalTheory.RowClaim.JetsAssembly.stepJets | exact GlobalTheory.RowClaim.JetsAssembly.stepJets | (intros; apply GlobalTheory.RowClaim.JetsAssembly.stepJets <;> assumption)
end _root_.GlobalTheory.T
