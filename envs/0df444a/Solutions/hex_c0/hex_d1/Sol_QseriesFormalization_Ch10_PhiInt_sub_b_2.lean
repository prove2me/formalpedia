-- Prove2me | solution 2 for QseriesFormalization.Ch10.PhiInt.sub_b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:34:19.546583+00:00
-- url     : https://prove2.me/submissions/94d575f3-a084-4fb5-8bc8-1ec8481d881e

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
set_option maxHeartbeats 120000
theorem solution (x y : PhiInt) : (x - y).b = x.b - y.b := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
