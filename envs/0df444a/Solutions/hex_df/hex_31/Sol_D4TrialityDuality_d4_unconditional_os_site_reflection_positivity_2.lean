-- Prove2me | solution 2 for D4TrialityDuality.d4_unconditional_os_site_reflection_positivity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:13.835103+00:00
-- url     : https://prove2.me/submissions/d9c9dc1b-db72-4fe8-bd1e-ce6449a7ee7e

import Mathlib
import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality
theorem solution :
    (d4Triangles.filter (fun p => straddlesX0 [⟨0,0,0,0⟩, p.1, p.2])).length = 0 ∧
    (d4Squares.filter (fun p => sqMaxX0 p - sqMinX0 p == 2)).length = 12 ∧
    (d4Squares.filter (fun p =>
      (sqMaxX0 p - sqMinX0 p == 2) &&
      let pts := sqCenteredPts p
      setEqV4 pts (pts.map v4Ref0))).length = 12 ∧
    (d4Squares.filter (fun p =>
      (sqMaxX0 p - sqMinX0 p == 2) &&
      let pts := sqCenteredPts p
      !(setEqV4 pts (pts.map v4Ref0)))).length = 0 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
