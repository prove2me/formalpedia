-- Prove2me | solution 1 for LateralTheory.Fin.EtaleLocalPropertyBasicClosure.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:08.608136+00:00
-- url     : https://prove2.me/submissions/fcf8ee8a-fe2d-4395-a476-36ed8c9d70aa

import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Theorems.hex_25.hex_3d.Thm_LateralTheory_Fin_EtaleLocalPropertyBasicClosure_etale_torsion_cohomology_localization_basic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleLocalPropertyBasicClosure
namespace LateralTheory.Fin.EtaleLocalPropertyBasicClosure
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleLocalPropertyBasicClosure := etale_torsion_cohomology_localization_basic
end LateralTheory.Fin.EtaleLocalPropertyBasicClosure
