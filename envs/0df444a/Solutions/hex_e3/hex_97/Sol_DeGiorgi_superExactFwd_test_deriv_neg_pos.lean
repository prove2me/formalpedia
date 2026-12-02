-- Prove2me | solution 1 for DeGiorgi.superExactFwd_test_deriv_neg_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:09:06.388651+00:00
-- url     : https://prove2.me/submissions/669bd78e-ae6d-46f5-b2ad-3c3dc60ab9d4

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    {ε p t : ℝ} (hε : 0 < ε) (_hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) :
    0 < -(deriv (superExactShiftReg ε (p - 1)) t) := by
  have hgap : 0 < 1 - p := by linarith
  have hbase_pos : 0 < ε + t := by positivity
  have hpos : 0 < (1 - p) * (ε + t) ^ (p - 2) := by
    exact mul_pos hgap (Real.rpow_pos_of_pos hbase_pos _)
  have hderiv_neg :
      -(deriv (superExactShiftReg ε (p - 1)) t) =
        (1 - p) * (ε + t) ^ (p - 2) := by
    rw [superExactShiftReg_deriv_eq_shifted (ε := ε) (a := p - 1) hε ht]
    ring_nf
  rw [hderiv_neg]
  exact hpos
end DeGiorgi
