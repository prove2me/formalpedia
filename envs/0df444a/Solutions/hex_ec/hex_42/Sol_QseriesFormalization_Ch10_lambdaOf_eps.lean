-- Prove2me | solution 1 for QseriesFormalization.Ch10.lambdaOf_eps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:58:44.548003+00:00
-- url     : https://prove2.me/submissions/8789cf11-23ca-4e43-9b69-a01318193b96

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
import Theorems.hex_3e.hex_42.Thm_QseriesFormalization_Ch10_toF4_eps_mul
import Theorems.hex_56.hex_cb.Thm_QseriesFormalization_Ch10_discreteLog_eps_shift

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) (hx : toF4 x ≠ (0, 0)) :
    lambdaOf (PhiInt.eps * x) = lambdaOf x + 1 := by
  unfold lambdaOf
  rw [toF4_eps_mul]
  exact discreteLog_eps_shift (toF4 x) hx
end QseriesFormalization.Ch10
