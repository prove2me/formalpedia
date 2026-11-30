-- Prove2me | solution 1 for GlobalTheory.T.classGroup_affineCurve_divisible_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:41:14.581605+00:00
-- url     : https://prove2.me/submissions/b86cdb55-25b2-446e-bd0b-cf1e452e0745

import Mathlib
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupAffineCurveDivisibleCharZero
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_8f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupAffineCurveDivisibleCharZeroStatement
import Theorems.hex_b7.hex_4a.Thm_GlobalTheory_classGroup_ringOfIntegers_divisible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.NeedB.ClDiv := by
  first | exact @GlobalTheory.classGroup_ringOfIntegers_divisible | exact GlobalTheory.classGroup_ringOfIntegers_divisible | (intros; apply GlobalTheory.classGroup_ringOfIntegers_divisible <;> assumption)
end _root_.GlobalTheory.T
