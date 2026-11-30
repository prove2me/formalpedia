-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardSlope_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:30.085948+00:00
-- url     : https://prove2.me/submissions/3b88b5cc-0db2-4a5d-a61f-a09af9ab64c6

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Theorems.hex_71.hex_34.Thm_V7_Stage6StrictDeterministic_hardSlope_eq_clipped
import Theorems.hex_ef.hex_81.Thm_V7_Stage6StrictDeterministic_clippedCoordinate_monotone

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (heps : 0 < eps) (hH : 0 < H) :
    Monotone (hardSlope eps H) := by
  intro x y hxy
  rw [hardSlope_eq_clipped hH, hardSlope_eq_clipped hH]
  exact mul_le_mul_of_nonneg_left (clippedCoordinate_monotone hH hxy) (by linarith)
end V7.Stage6StrictDeterministic
