-- Prove2me | solution 1 for OV98.deltaMat_3_sym_boundary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:53:42.530157+00:00
-- url     : https://prove2.me/submissions/1cc67280-ea5c-4712-bd38-2d36bc43f9dd

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_22.hex_97.Thm_OV98_detMat_sym3
import Theorems.hex_3a.hex_75.Thm_OV98_diagMinorSum_sym3
import Theorems.hex_fe.hex_60.Thm_OV98_permMat_sym3

open OV98

theorem solution (d1 d2 d3 x y z : Int)
    (hdet : detMat 3 (sym3 d1 d2 d3 x y z) = 0) :
    deltaMat 3 (sym3 d1 d2 d3 x y z) =
    2 * (4 * (d1 * (z * z) + d2 * (y * y) + d3 * (x * x)) - 3 * (d1 * d2 * d3)) := by
  unfold deltaMat phiTop
  rw [permMat_sym3, diagMinorSum_sym3, hdet]
  rw [detMat_sym3] at hdet
  omega
