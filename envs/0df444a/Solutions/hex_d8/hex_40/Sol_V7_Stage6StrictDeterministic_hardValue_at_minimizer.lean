-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardValue_at_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:31:47.754672+00:00
-- url     : https://prove2.me/submissions/84a6aab3-4722-44cc-aba2-8772daf982a9

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Theorems.hex_2a.hex_5f.Thm_V7_Stage6StrictDeterministic_hardValue_of_middle

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (hH : 0 < H) :
    hardValue eps H (2 * H) = -3 * eps * H := by
  rw [hardValue_of_middle (by linarith : H < 2 * H) (by linarith : 2 * H ≤ 3 * H)]
  field_simp [ne_of_gt hH]
  ring
end V7.Stage6StrictDeterministic
