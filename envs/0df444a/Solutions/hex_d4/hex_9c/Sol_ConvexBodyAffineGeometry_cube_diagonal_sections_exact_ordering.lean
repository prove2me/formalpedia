-- Prove2me | solution 1 for ConvexBodyAffineGeometry.cube_diagonal_sections_exact_ordering
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:59:02.843017+00:00
-- url     : https://prove2.me/submissions/d6904fc6-5ba9-4869-983f-734628777c61

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution
    (piN : Int) (hlo : 314 ≤ piN) (hhi : piN ≤ 315) :
    cubeSecSqNum 1 * cubeSecSqDen 3 < cubeSecSqNum 3 * cubeSecSqDen 1 ∧
    cubeSecSqNum 3 * cubeSecSqDen 4 < cubeSecSqNum 4 * cubeSecSqDen 3 ∧
    cubeSecSqNum 4 * cubeSecSqDen 5 < cubeSecSqNum 5 * cubeSecSqDen 4 ∧
    cubeSecSqNum 5 * piN < 600 * cubeSecSqDen 5 ∧
    600 * cubeSecSqDen 2 < cubeSecSqNum 2 * piN := by
  have cases : piN = 314 ∨ piN = 315 := by omega
  rcases cases with rfl | rfl <;> decide
