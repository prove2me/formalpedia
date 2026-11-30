-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.clippedCoordinate_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:12.150976+00:00
-- url     : https://prove2.me/submissions/677c4145-73a5-468a-83f3-3e2b4d7710db

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {H : ℝ} (hH : 0 < H) :
    Monotone (clippedCoordinate H) := by
  intro x y hxy
  unfold clippedCoordinate
  apply min_le_min le_rfl
  apply max_le_max le_rfl
  have := div_le_div_of_nonneg_right hxy hH.le
  linarith
end V7.Stage6StrictDeterministic
