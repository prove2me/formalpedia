-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.LeafMat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:11.458827+00:00
-- url     : https://prove2.me/submissions/de587d5b-35c2-4641-a90f-e7f6281e26a9

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_25.hex_9c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafMatPf
import Theorems.hex_81.hex_97.Thm_LateralTheory_CohomologicalPurity_MatPf_glue_dom
import Theorems.hex_49.hex_c6.Thm_LateralTheory_CohomologicalPurity_MatPf_dom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution : LateralTheory.CohomologicalPurity.Cl.LeafMat := LateralTheory.CohomologicalPurity.MatPf.glue_dom LateralTheory.CohomologicalPurity.MatPf.dom
end LateralTheory.CohomologicalPurity.Cl
