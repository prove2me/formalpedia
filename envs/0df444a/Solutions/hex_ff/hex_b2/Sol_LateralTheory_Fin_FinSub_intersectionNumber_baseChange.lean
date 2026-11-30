-- Prove2me | solution 1 for LateralTheory.Fin.FinSub.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:59:24.233778+00:00
-- url     : https://prove2.me/submissions/a00d21dc-dc42-46d4-a84f-d174cd67a853

import Definitions.hex_25.hex_64.Def_Development_EtaleCohomology_DivisorCycles_FinSubOf
import Definitions.hex_8b.hex_a4.Def_Development_EtaleCohomology_DivisorCycles_FinFinSub
import Theorems.hex_f9.hex_d2.Thm_LateralTheory_Fin_FinSub_finite_subrepresentation_etale_charpoly_instance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinSub
namespace LateralTheory.Fin.FinSub
theorem _root_.solution : LateralTheory.DivDb.FinSub := finite_subrepresentation_etale_charpoly_instance
end LateralTheory.Fin.FinSub
