-- Prove2me | solution 1 for LateralTheory.Fin.Limit.etale_cohomology_commutes_with_inverse_limits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:02:28.431666+00:00
-- url     : https://prove2.me/submissions/2401bd18-95e1-4cd5-ac16-34c86da5dcbb

import Definitions.hex_0e.hex_10.Def_Development_EtaleCohomology_KummerTheory_LimExtHlPf
import Definitions.hex_c8.hex_e7.Def_Development_EtaleCohomology_KummerTheory_LimLHPf
import Definitions.hex_c5.hex_64.Def_Development_EtaleCohomology_KummerTheory_LimAssemblePf
import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf
import Definitions.hex_38.hex_95.Def_Development_EtaleCohomology_KummerTheory_FinLimit
import Theorems.hex_72.hex_d6.Thm_LateralTheory_Fin_Limit_etale_limit_extension_groups_henselian_in_inverse_limits_assembly
import Theorems.hex_3d.hex_07.Thm_LateralTheory_Fin_Limit_etale_limit_local_homotopy_compatible_in_inverse_limits_assembly
import Theorems.hex_6e.hex_2f.Thm_LateralTheory_Fin_Limit_etale_limit_cohomology_assembled_from_stages
import Theorems.hex_1f.hex_50.Thm_LateralTheory_KummerTheory_Limit_of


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
theorem _root_.solution : LateralTheory.KummerTheory.Limit := by
  apply LateralTheory.KummerTheory.Limit_of <;> first | exact etale_limit_extension_groups_henselian_in_inverse_limits_assembly | exact etale_limit_local_homotopy_compatible_in_inverse_limits_assembly | exact etale_limit_cohomology_assembled_from_stages
end LateralTheory.Fin.Limit
