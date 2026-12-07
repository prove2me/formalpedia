-- Prove2me | solution 2 for BKAR.Forest.continuous_orderMeasurableEquivOfOrder_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:49.270214+00:00
-- url     : https://prove2.me/submissions/0c2a74e0-35fe-4764-9514-872ea8916488

import Definitions.hex_fc.hex_79.Def_BKAR_CubePartition_SimplexSector_Singleton
import Definitions.hex_79.hex_b9.Def_BKAR_CubePartition_SimplexSector_Equiv
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
open MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution
    (F : Forest V) {order : List (Edge V)} (horder : order ∈ F.edgeOrders) :
    Continuous
      (fun ts : Fin order.length → ℝ =>
        (F.orderMeasurableEquivOfOrder horder).symm ts) := by 
  first | fun_prop | (intros; fun_prop) | continuity | measurability | simp | simp_all
