-- Prove2me | solution 1 for GlobalTheory.T.rowTest_definitePeriods_invariant_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:46:13.733522+00:00
-- url     : https://prove2.me/submissions/cfd0c356-b711-4fef-b554-fccd7dfbdc58

import Mathlib
import Definitions.hex_61.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodsInvariantFunctional
import Definitions.hex_28.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodsOnLineOfInvLine
import Definitions.hex_9e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodsInvariantFunctionalStatement
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_98.hex_43.Thm_GlobalTheory_RowReal_invLine_big


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RowClaim GlobalTheory.RowReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Big fun ch => InvLine ch := by
  first | exact @GlobalTheory.RowReal.invLine_big | exact GlobalTheory.RowReal.invLine_big | (intros; apply GlobalTheory.RowReal.invLine_big <;> assumption)
end _root_.GlobalTheory.T
