-- Prove2me | solution 2 for D4TrialityDuality.d4_s3_triality_square_triangle_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.628817+00:00
-- url     : https://prove2.me/submissions/dd52214c-278b-4858-8f72-b878e98b6d11

import Mathlib
import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality
theorem solution :
    d4Roots.length = 24 ∧
    d4Roots.all (fun v => v4NormSq v == 2) = true ∧
    d4Triangles.length = 96 ∧
    d4Triangles.all isRainbowTri = true ∧
    d4Squares.length = 72 ∧
    (d4Squares.filter isPlanarSq).length = 24 ∧
    (d4Squares.filter isCrossBlockSq).length = 48 ∧
    d4Squares.all isIntraBlockSq = true ∧
    d4Roots.all (fun r => (d4Roots.filter (fun u => isD4Root (v4Sub u r))).length == 8) = true := by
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
