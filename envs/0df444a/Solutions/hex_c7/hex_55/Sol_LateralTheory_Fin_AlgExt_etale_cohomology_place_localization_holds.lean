-- Prove2me | solution 1 for LateralTheory.Fin.AlgExt.etale_cohomology_place_localization_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:12:05.856365+00:00
-- url     : https://prove2.me/submissions/b4746c5a-b58d-4018-889f-f130e7bb2e2d

import Definitions.hex_8f.hex_fb.Def_Development_EtaleCohomology_KummerTheory_PlaceResGoodPf
import Definitions.hex_3b.hex_3f.Def_Development_EtaleCohomology_KummerTheory_PlaceStepPf
import Definitions.hex_c9.hex_ae.Def_Development_EtaleCohomology_KummerTheory_PlaceExPfZorn
import Definitions.hex_95.hex_cf.Def_Development_EtaleCohomology_KummerTheory_PlacePfVal
import Definitions.hex_43.hex_b1.Def_Development_EtaleCohomology_KummerTheory_AlgExtPf
import Definitions.hex_f5.hex_71.Def_Development_EtaleCohomology_KummerTheory_FinAlgExt
import Theorems.hex_8e.hex_0d.Thm_LateralTheory_Fin_AlgExt_etale_cohomology_place_localization_exists
import Theorems.hex_f7.hex_2b.Thm_LateralTheory_KummerTheory_Place_of_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.AlgExt
namespace LateralTheory.Fin.AlgExt
theorem _root_.solution : LateralTheory.KummerTheory.Place := by
  apply LateralTheory.KummerTheory.Place_of_ex <;> first | exact etale_cohomology_place_localization_exists
end LateralTheory.Fin.AlgExt
