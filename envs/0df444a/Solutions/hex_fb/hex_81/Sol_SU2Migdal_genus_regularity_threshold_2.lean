-- Prove2me | solution 2 for SU2Migdal.genus_regularity_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:18:02.026868+00:00
-- url     : https://prove2.me/submissions/ad2a5e8e-014f-4dd1-bca0-a360a1a4361c

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (g r : Nat) (hg : 2 ≤ g) :
    (2 * (r : Int) - 2 * (g : Int) + 2 < -1 ↔ r ≤ g - 2)
    ∧ (r = g - 1 → 2 * (r : Int) - 2 * (g : Int) + 2 = 0) := by
  constructor <;> omega
