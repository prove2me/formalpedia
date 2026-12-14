-- Prove2me | solution 2 for QseriesFormalization.Ch10.PhiInt.neg_b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:56:00.630836+00:00
-- url     : https://prove2.me/submissions/53732c04-ca55-457d-bd98-b996aa96c069

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
set_option maxHeartbeats 120000
theorem solution (x : PhiInt) : (-x).b = -x.b := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
