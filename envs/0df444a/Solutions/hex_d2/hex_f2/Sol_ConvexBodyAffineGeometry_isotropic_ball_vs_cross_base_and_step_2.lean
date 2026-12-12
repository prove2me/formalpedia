-- Prove2me | solution 2 for ConvexBodyAffineGeometry.isotropic_ball_vs_cross_base_and_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:48:43.544035+00:00
-- url     : https://prove2.me/submissions/1de8fd90-5202-4ed6-aa04-e24785743da5

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution (piN : Int) (hpi : 314 ≤ piN) :
    90000 < piN ^ 2 ∧
    80000 < piN ^ 2 ∧
    6250000 < 81 * piN ^ 2 := by
  have hlo2 : 314 ^ 2 ≤ piN ^ 2 := by
    have : piN ^ 2 - 314 ^ 2 = (piN - 314) * (piN + 314) := by grind
    have := Int.mul_nonneg (by omega : 0 ≤ piN - 314) (by omega : 0 ≤ piN + 314)
    omega
  exact ⟨by omega, by omega, by omega⟩
