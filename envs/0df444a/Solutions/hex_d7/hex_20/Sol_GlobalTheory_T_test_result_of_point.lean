-- Prove2me | solution 1 for GlobalTheory.T.test_result_of_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:07:40.324146+00:00
-- url     : https://prove2.me/submissions/1bb3df69-b3e3-4af8-9992-69b991cb3fd3

import Mathlib
import Definitions.hex_4b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestResultOfPoint
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestResultOfPointStatement
import Theorems.hex_cb.hex_07.Thm_GlobalTheory_HalfGeo_testSt_of_ptSt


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
theorem _root_.solution : PtSt → TestSt := by
  first | exact @GlobalTheory.HalfGeo.testSt_of_ptSt | exact GlobalTheory.HalfGeo.testSt_of_ptSt | (intros; apply GlobalTheory.HalfGeo.testSt_of_ptSt <;> assumption)
end _root_.GlobalTheory.T
