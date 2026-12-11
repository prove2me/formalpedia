-- Prove2me | solution 1 for SU2Migdal.sl2_fricke_klein_commutator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:17:16.786917+00:00
-- url     : https://prove2.me/submissions/fa5108c2-3e80-456f-b4cd-4c7c4ea3d598

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (A B : IntMat2)
    (hA : IntMat2.det A = 1) (hB : IntMat2.det B = 1) :
    let X := IntMat2.tr A
    let Y := IntMat2.tr B
    let Z := IntMat2.tr (IntMat2.mul A B)
    IntMat2.tr (IntMat2.mul (IntMat2.mul A B) (IntMat2.mul (IntMat2.adj A) (IntMat2.adj B))) =
      X * X + Y * Y + Z * Z - X * Y * Z - 2 := by
  rcases A with ⟨a1, a2, a3, a4⟩; rcases B with ⟨b1, b2, b3, b4⟩
  dsimp [IntMat2.mul, IntMat2.tr, IntMat2.det, IntMat2.adj] at hA hB ⊢; grind
