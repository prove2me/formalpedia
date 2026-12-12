-- Prove2me | solution 1 for ConvexBodyAffineGeometry.isotropic_ball_vs_cross_base_and_step
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:52:25.112419+00:00
-- url     : https://prove2.me/submissions/c60af90d-88a9-4963-b1b8-19988c069097

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution (piN : Int) (hpi : 314 ≤ piN) :
    90000 < piN ^ 2 ∧
    80000 < piN ^ 2 ∧
    6250000 < 81 * piN ^ 2 := by
  have hsq := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 314) hpi
  have eq : piN ^ 2 = piN * piN := by rw [Int.pow_succ piN 1, Int.pow_one]
  rw [eq]
  omega
