-- Prove2me | solution 2 for SU2Migdal.sl2_trace_inv_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:16:43.228602+00:00
-- url     : https://prove2.me/submissions/8940d849-3c32-424b-bb78-3cd54bfeea69

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (A B : IntMat2) :
    IntMat2.tr (IntMat2.mul A B) + IntMat2.tr (IntMat2.mul A (IntMat2.adj B)) =
      IntMat2.tr A * IntMat2.tr B := by
  rcases A with ⟨a1, a2, a3, a4⟩; rcases B with ⟨b1, b2, b3, b4⟩
  dsimp [IntMat2.mul, IntMat2.tr, IntMat2.adj]; grind
