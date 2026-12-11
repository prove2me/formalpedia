-- Prove2me | solution 1 for SU2Migdal.sl2_trace_inv_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:16:11.703169+00:00
-- url     : https://prove2.me/submissions/398fafe1-261d-4102-8adb-fd4c3e46d1a3

import Mathlib
import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2
theorem solution (A B : IntMat2) :
    IntMat2.tr (IntMat2.mul A B) + IntMat2.tr (IntMat2.mul A (IntMat2.adj B)) =
      IntMat2.tr A * IntMat2.tr B := by
  simp only [IntMat2.tr, IntMat2.mul, IntMat2.adj]
  ring
