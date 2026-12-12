-- Prove2me | solution 1 for ConvexBodyAffineGeometry.mahler_lp_sym_weight_convexity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:46:16.634341+00:00
-- url     : https://prove2.me/submissions/0938146c-3922-404c-8af5-c5a12dcd6e6a

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg

open ConvexBodyAffineGeometry

theorem solution
    (S a b : Int) (ha0 : 0 ≤ a) (haS : a ≤ S) (hb0 : 0 ≤ b) (hbS : b ≤ S) :
    2 * a * b ≤ a ^ 2 + b ^ 2 ∧
    S ^ 2 * (a ^ 2 + b ^ 2) ≤ S ^ 4 + a ^ 2 * b ^ 2 := by
  have hlo : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
    have : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by grind
    have := sq_nonneg (a - b)
    omega
  have hhi : S ^ 2 * (a ^ 2 + b ^ 2) ≤ S ^ 4 + a ^ 2 * b ^ 2 := by
    have hid : S ^ 4 + a ^ 2 * b ^ 2 - S ^ 2 * (a ^ 2 + b ^ 2) = (S ^ 2 - a ^ 2) * (S ^ 2 - b ^ 2) := by
      grind
    have hSa : 0 ≤ S ^ 2 - a ^ 2 := by
      have : S ^ 2 - a ^ 2 = (S - a) * (S + a) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    have hSb : 0 ≤ S ^ 2 - b ^ 2 := by
      have : S ^ 2 - b ^ 2 = (S - b) * (S + b) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    have hprod := Int.mul_nonneg hSa hSb
    omega
  exact ⟨hlo, hhi⟩
