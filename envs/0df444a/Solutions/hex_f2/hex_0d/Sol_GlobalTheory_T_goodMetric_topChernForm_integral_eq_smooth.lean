-- Prove2me | solution 1 for GlobalTheory.T.goodMetric_topChernForm_integral_eq_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:35:02.753941+00:00
-- url     : https://prove2.me/submissions/4d92b406-415c-4727-80a8-2ce792875d67

import Mathlib
import Definitions.hex_85.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricTopChernFormIntegralEqSmooth
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_b2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricTopChernFormIntegralEqSmoothStatement
import Theorems.hex_76.hex_2f.Thm_GlobalTheory_GoodTop_goodTopChernForm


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
theorem _root_.solution : GlobalTheory.Published.GoodTopChernForm := by
  first | exact @GlobalTheory.GoodTop.goodTopChernForm | exact GlobalTheory.GoodTop.goodTopChernForm | (intros; apply GlobalTheory.GoodTop.goodTopChernForm <;> assumption)
end _root_.GlobalTheory.T
