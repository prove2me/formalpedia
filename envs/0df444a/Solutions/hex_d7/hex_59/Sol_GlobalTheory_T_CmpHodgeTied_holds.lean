-- Prove2me | solution 1 for GlobalTheory.T.CmpHodgeTied_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:22:23.105555+00:00
-- url     : https://prove2.me/submissions/2757f68b-b4bf-415e-a702-22230fdf8b01

import Mathlib
import Definitions.hex_24.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmpHodgeTiedHolds
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_35.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmpHodgeTiedHoldsStatement
import Theorems.hex_e4.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_CmpTied_cmpHodgeTied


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
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.HodgeComparisonCompatibility := by
  first | exact @GlobalTheory.CompanionTheory.Ar.CmpTied.cmpHodgeTied | exact GlobalTheory.CompanionTheory.Ar.CmpTied.cmpHodgeTied | (intros; apply GlobalTheory.CompanionTheory.Ar.CmpTied.cmpHodgeTied <;> assumption)
end _root_.GlobalTheory.T
