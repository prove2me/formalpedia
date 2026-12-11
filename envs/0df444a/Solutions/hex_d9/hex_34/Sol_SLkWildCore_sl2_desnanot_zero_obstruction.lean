-- Prove2me | solution 1 for SLkWildCore.sl2_desnanot_zero_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:18:59.626976+00:00
-- url     : https://prove2.me/submissions/653a22ce-292b-4f1c-b363-eadc1137936b

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT
import Theorems.hex_2a.hex_75.Thm_SLkWildCore_desnanot_jacobi_3x3

open SLkWildCore SLkWildCore.C8Config

theorem solution (a b c d e f g h i : Int)
    (hNW : det2 a b d e = 1) (hNE : det2 b c e f = 1)
    (hSW : det2 d e g h = 1) (hSE : det2 e f h i = 1) :
    e * det3 a b c d e f g h i = 0 := by
  rw [desnanot_jacobi_3x3, hNW, hNE, hSW, hSE]
  decide
