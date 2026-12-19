-- Prove2me | solution 1 for GlobalTheory.T.chernNumbers_eq_integral_chernForms_smoothMetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:25:55.126177+00:00
-- url     : https://prove2.me/submissions/bcc94660-a93f-4b97-b8a7-002882b99a73

import Mathlib
import Definitions.hex_f0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernNumbersEqIntegralChernFormsSmoothMetric
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_23.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernNumbersEqIntegralChernFormsSmoothMetricStatement
import Theorems.hex_e1.hex_e3.Thm_GlobalTheory_ChernDegree_chernWeilNumbers_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.ChernWeilNumbers := by
  first | exact @GlobalTheory.ChernDegree.chernWeilNumbers_holds | exact GlobalTheory.ChernDegree.chernWeilNumbers_holds | (intros; apply GlobalTheory.ChernDegree.chernWeilNumbers_holds <;> assumption)
end _root_.GlobalTheory.T
