-- Prove2me | solution 1 for SU2Migdal.pEval_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:10:53.983918+00:00
-- url     : https://prove2.me/submissions/05fb5858-946f-4ed1-9842-9f0150f3331e

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN
import Theorems.hex_63.hex_d1.Thm_SU2Migdal_pEval_add
import Theorems.hex_ab.hex_92.Thm_SU2Migdal_pEval_neg

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p q : Poly) (w : Int) :
    pEval (pSub p q) w = pEval p w - pEval q w := by
  simp only [pSub, pEval_add, pEval_neg]; grind
