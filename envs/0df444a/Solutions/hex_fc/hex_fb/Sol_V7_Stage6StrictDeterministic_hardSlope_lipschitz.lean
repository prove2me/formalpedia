-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardSlope_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:38.410186+00:00
-- url     : https://prove2.me/submissions/016cfc49-81c7-4384-94b9-cb539d0c82cf

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Theorems.hex_71.hex_34.Thm_V7_Stage6StrictDeterministic_hardSlope_eq_clipped
import Theorems.hex_07.hex_dd.Thm_V7_Stage6StrictDeterministic_clippedCoordinate_lipschitz

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (heps : 0 < eps) (hH : 0 < H)
    (x y : ℝ) :
    |hardSlope eps H x - hardSlope eps H y| ≤
      ((2 * eps) / H) * |x - y| := by
  rw [hardSlope_eq_clipped hH, hardSlope_eq_clipped hH]
  have hclip := clippedCoordinate_lipschitz H x y
  have hg : 0 ≤ 2 * eps := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hclip hg
  have habs : |x / H - 2 - (y / H - 2)| = |x - y| / H := by
    have heq : x / H - 2 - (y / H - 2) = (x - y) / H := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hH]
  rw [habs] at hscaled
  calc
    |2 * eps * clippedCoordinate H x - 2 * eps * clippedCoordinate H y| =
        (2 * eps) * |clippedCoordinate H x - clippedCoordinate H y| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hg]
    _ ≤ (2 * eps) * (|x - y| / H) := hscaled
    _ = (2 * eps / H) * |x - y| := by ring
end V7.Stage6StrictDeterministic
