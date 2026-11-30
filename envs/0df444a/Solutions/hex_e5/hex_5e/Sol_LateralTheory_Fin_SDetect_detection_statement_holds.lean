-- Prove2me | solution 1 for LateralTheory.Fin.SDetect.detection_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:55.474972+00:00
-- url     : https://prove2.me/submissions/6eff1220-a1c2-4b25-a1ec-179867cf43e7

import Definitions.hex_a9.hex_17.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SDetectCut
import Definitions.hex_b7.hex_5a.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSDetect
import Theorems.hex_90.hex_05.Thm_LateralTheory_Q_SDetectCut_goal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SDetect
namespace LateralTheory.Fin.SDetect
theorem _root_.solution : UpperTheory.V.ZK.SDetect := by
  apply LateralTheory.Q.SDetectCut.goal
end LateralTheory.Fin.SDetect
