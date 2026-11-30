-- Prove2me | solution 1 for V7.Stage2.two_rpow_gt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:42:24.635266+00:00
-- url     : https://prove2.me/submissions/298324fb-e833-4f4c-a1f0-bf5822d551b8

import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_a6.hex_54.Def_V7_Proofs_Stage2_Geometric

set_option autoImplicit true
open V7
open V7.Stage2
open scoped BigOperators
namespace V7.Stage2
theorem _root_.solution {a : ℝ} (ha : 0 < a) :
    1 < (2 : ℝ) ^ a :=
  Real.one_lt_rpow (by norm_num) ha
end V7.Stage2
