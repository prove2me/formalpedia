-- Prove2me | solution 1 for LateralTheory.Fin.Limit.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:51.291377+00:00
-- url     : https://prove2.me/submissions/25b6b4ee-467e-4ded-86a7-f4fc1703a51b

import Definitions.hex_0e.hex_10.Def_Development_EtaleCohomology_KummerTheory_LimExtHlPf
import Definitions.hex_c8.hex_e7.Def_Development_EtaleCohomology_KummerTheory_LimLHPf
import Definitions.hex_c5.hex_64.Def_Development_EtaleCohomology_KummerTheory_LimAssemblePf
import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf
import Definitions.hex_38.hex_95.Def_Development_EtaleCohomology_KummerTheory_FinLimit
import Theorems.hex_d4.hex_e9.Thm_LateralTheory_Fin_Limit_etale_cohomology_commutes_with_inverse_limits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.Limit
namespace LateralTheory.Fin.Limit
theorem _root_.solution : LateralTheory.KummerTheory.Limit := etale_cohomology_commutes_with_inverse_limits
end LateralTheory.Fin.Limit
