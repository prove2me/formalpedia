-- Prove2me | solution 1 for GlobalTheory.T.chebotarev_degreeOne_valuationSubrings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:07:05.042455+00:00
-- url     : https://prove2.me/submissions/179f303c-6812-4655-bffe-6bd18a5df8d2

import Mathlib
import Definitions.hex_a5.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChebotarevDegreeOneValuationSubrings
import Definitions.hex_48.hex_bf.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModChebOm
import Definitions.hex_b5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChebotarevDegreeOneValuationSubringsStatement
import Theorems.hex_3c.hex_4f.Thm_GlobalTheory_chebOmSt_holds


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
theorem _root_.solution : ReciprocityTheory.ChartRestriction.L1.ChebOmSt := by
  first | exact @GlobalTheory.chebOmSt_holds | exact GlobalTheory.chebOmSt_holds | (intros; apply GlobalTheory.chebOmSt_holds <;> assumption)
end _root_.GlobalTheory.T
