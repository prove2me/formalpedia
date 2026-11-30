-- Prove2me | solution 1 for LateralTheory.Fin.EtalePrimitiveRootsExistLocally.etale_torsion_cohomology_primary_localization_kummer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:09:29.68474+00:00
-- url     : https://prove2.me/submissions/40f575e9-bae5-46a5-8d6c-10a3b198d8e6

import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_c4.hex_32.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyPrimaryLocalization
import Theorems.hex_9a.hex_74.Thm_LateralTheory_EtaleFoundations_etale_locally_kummer_roots_of_units_of_invertible_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtalePrimitiveRootsExistLocally
namespace LateralTheory.Fin.EtalePrimitiveRootsExistLocally
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleLocallyKummerRootsOfUnits := by
  apply LateralTheory.EtaleFoundations.etale_locally_kummer_roots_of_units_of_invertible_order
end LateralTheory.Fin.EtalePrimitiveRootsExistLocally
