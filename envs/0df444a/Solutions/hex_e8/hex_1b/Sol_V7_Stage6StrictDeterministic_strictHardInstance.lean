-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.strictHardInstance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:30.901095+00:00
-- url     : https://prove2.me/submissions/4bebe1bd-7a72-4e08-bfd7-30945f3a35fb

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Theorems.hex_76.hex_2a.Thm_V7_Stage6StrictDeterministic_strictHard_coordinateGradient
import Theorems.hex_f4.hex_95.Thm_V7_Stage6StrictDeterministic_strictHard_convex
import Theorems.hex_5a.hex_ba.Thm_V7_Stage6StrictDeterministic_strictHard_coercive
import Theorems.hex_8d.hex_00.Thm_V7_Stage6StrictDeterministic_strictHard_uniqueMinimizer
import Theorems.hex_b0.hex_4e.Thm_V7_Stage6StrictDeterministic_strictHard_exactLipschitz
import Theorems.hex_b4.hex_8c.Thm_V7_Stage6StrictDeterministic_strictHard_radius

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (heps : 0 < eps) (hH : 0 < H) :
    StrictHardInstance eps x0 H ((2 * eps) / H) (2 * H)
      (hardOracle eps x0 H) (hardMinimizer x0 H) := by
  refine ⟨hH, rfl, rfl, strictHard_convex x0 heps hH,
    strictHard_coercive x0 heps hH, strictHard_coordinateGradient x0 hH,
    strictHard_uniqueMinimizer x0 heps hH,
    strictHard_exactLipschitz x0 heps hH, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) hH
  · exact (strictHard_radius x0 hH).symm
  · field_simp [ne_of_gt heps, ne_of_gt hH]
    ring
end V7.Stage6StrictDeterministic
