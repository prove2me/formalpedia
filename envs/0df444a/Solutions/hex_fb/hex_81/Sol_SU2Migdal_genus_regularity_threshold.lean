-- Prove2me | solution 1 for SU2Migdal.genus_regularity_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:16:09.742823+00:00
-- url     : https://prove2.me/submissions/bdca556e-c5b7-4c2d-af4c-c8f1fc2d40a4

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2
theorem solution (g r : Nat) (hg : 2 ≤ g) :
    (2 * (r : Int) - 2 * (g : Int) + 2 < -1 ↔ r ≤ g - 2)
    ∧ (r = g - 1 → 2 * (r : Int) - 2 * (g : Int) + 2 = 0) := by
  constructor
  · constructor <;> intro h <;> omega
  · intro h; omega
