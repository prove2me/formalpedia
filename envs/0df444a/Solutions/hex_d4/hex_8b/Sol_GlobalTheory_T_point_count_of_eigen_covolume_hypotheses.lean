-- Prove2me | solution 1 for GlobalTheory.T.point_count_of_eigen_covolume_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:56:33.184512+00:00
-- url     : https://prove2.me/submissions/89bda8e9-e2ea-4b94-8c08-5326639db78c

import Mathlib
import Definitions.hex_aa.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointCountOfEigenCovolumeHypotheses
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_7f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointCountOfEigenCovolumeHypothesesStatement
import Theorems.hex_a7.hex_1c.Thm_GlobalTheory_DetHT_pointSt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DetHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : BridgeSt → EigSt → CovolSt → PointSt := by
  first | exact @GlobalTheory.DetHT.pointSt_of | exact GlobalTheory.DetHT.pointSt_of | (intros; apply GlobalTheory.DetHT.pointSt_of <;> assumption)
end _root_.GlobalTheory.T
