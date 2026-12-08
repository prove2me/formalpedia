-- Prove2me | solution 3 for BKAR.Forest.continuous_orderMeasurableEquivOfOrder_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:33:55.402134+00:00
-- url     : https://prove2.me/submissions/82aac911-a97d-49a5-a031-9ebb6fedecff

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold order.length; try unfold F.orderMeasurableEquivOfOrder; try unfold symm; first | fun_prop | continuity | measurability | simp_all | aesop)
