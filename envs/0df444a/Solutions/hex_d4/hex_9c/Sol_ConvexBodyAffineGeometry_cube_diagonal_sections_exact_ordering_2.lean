-- Prove2me | solution 2 for ConvexBodyAffineGeometry.cube_diagonal_sections_exact_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:48:54.764005+00:00
-- url     : https://prove2.me/submissions/a3bb881e-e5d8-4e44-a580-92218d7b207c

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution
    (piN : Int) (hlo : 314 ≤ piN) (hhi : piN ≤ 315) :
    cubeSecSqNum 1 * cubeSecSqDen 3 < cubeSecSqNum 3 * cubeSecSqDen 1 ∧
    cubeSecSqNum 3 * cubeSecSqDen 4 < cubeSecSqNum 4 * cubeSecSqDen 3 ∧
    cubeSecSqNum 4 * cubeSecSqDen 5 < cubeSecSqNum 5 * cubeSecSqDen 4 ∧
    cubeSecSqNum 5 * piN < 600 * cubeSecSqDen 5 ∧
    600 * cubeSecSqDen 2 < cubeSecSqNum 2 * piN := by
  have h13 : cubeSecSqNum 1 * cubeSecSqDen 3 < cubeSecSqNum 3 * cubeSecSqDen 1 := by decide
  have h34 : cubeSecSqNum 3 * cubeSecSqDen 4 < cubeSecSqNum 4 * cubeSecSqDen 3 := by decide
  have h45 : cubeSecSqNum 4 * cubeSecSqDen 5 < cubeSecSqNum 5 * cubeSecSqDen 4 := by decide
  have hN5 : cubeSecSqNum 5 = 264500 := by decide
  have hD5 : cubeSecSqDen 5 = 147456 := by decide
  have hN2 : cubeSecSqNum 2 = 8 := by decide
  have hD2 : cubeSecSqDen 2 = 4 := by decide
  rw [hN5, hD5, hN2, hD2]
  exact ⟨h13, h34, h45, by omega, by omega⟩
