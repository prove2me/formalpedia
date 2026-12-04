-- Prove2me | solution 1 for LateralTheory.Fin.LeafAW.etale_purity_aw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:03:30.630554+00:00
-- url     : https://prove2.me/submissions/de37a414-58d1-4d3a-a239-7015e3ebf688

import Definitions.hex_79.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutFin
import Definitions.hex_55.hex_ac.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafAW
import Theorems.hex_20.hex_53.Thm_LateralTheory_CohomologicalPurity_LeafAWCut_LeafAW_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafAW
namespace LateralTheory.Fin.LeafAW
theorem _root_.solution : LateralTheory.CohomologicalPurity.LeafAW := by
  apply LateralTheory.CohomologicalPurity.LeafAWCut.LeafAW_of
end LateralTheory.Fin.LeafAW
