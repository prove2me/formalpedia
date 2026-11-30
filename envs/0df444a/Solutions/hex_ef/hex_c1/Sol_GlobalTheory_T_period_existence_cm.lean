-- Prove2me | solution 1 for GlobalTheory.T.period_existence_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:40.213656+00:00
-- url     : https://prove2.me/submissions/608afd29-8c04-4baa-9317-f30678cff188

import Mathlib
import Definitions.hex_88.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodExistenceCm
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_ba.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodExistenceCmStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_36.hex_04.Thm_GlobalTheory_LatVal_periodEx_of_mainTheorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.EllipticMainTheoremCM → PeriodEx := by
  first | exact @GlobalTheory.LatVal.periodEx_of_mainTheorem | exact GlobalTheory.LatVal.periodEx_of_mainTheorem | (intros; apply GlobalTheory.LatVal.periodEx_of_mainTheorem <;> assumption)
end _root_.GlobalTheory.T
