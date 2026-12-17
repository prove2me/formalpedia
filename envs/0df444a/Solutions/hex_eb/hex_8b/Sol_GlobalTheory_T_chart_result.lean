-- Prove2me | solution 1 for GlobalTheory.T.chart_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:50:14.897485+00:00
-- url     : https://prove2.me/submissions/f370cfad-58f1-43b0-97c0-ab5d86e6b902

import Mathlib
import Definitions.hex_23.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_7c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartResultStatement
import Theorems.hex_40.hex_cb.Thm_GlobalTheory_HalfGeo_chartSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HalfGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ChartSt := by
  first | exact @GlobalTheory.HalfGeo.chartSt_holds | exact GlobalTheory.HalfGeo.chartSt_holds | (intros; apply GlobalTheory.HalfGeo.chartSt_holds <;> assumption)
end _root_.GlobalTheory.T
