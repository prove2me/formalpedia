-- Prove2me | solution 1 for CanonicalStiefelLieSync.polyEval_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:18:38.630256+00:00
-- url     : https://prove2.me/submissions/861e9c6f-c743-4c52-85db-1304cdfb5e67

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_45.hex_12.Thm_CanonicalStiefelLieSync_polyEval_scale

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (p : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyNeg p) x0 x1 x2 x3 = -(polyEval p x0 x1 x2 x3) := by
  simp [polyNeg, polyEval_scale]
