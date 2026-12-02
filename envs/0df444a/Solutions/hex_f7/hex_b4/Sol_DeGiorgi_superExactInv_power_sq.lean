-- Prove2me | solution 1 for DeGiorgi.superExactInv_power_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:09:00.278447+00:00
-- url     : https://prove2.me/submissions/ee47d3a8-6f82-4a92-82f2-1b669010da2d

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
    {ε p t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    (superExactShiftPow ε (-(p / 2)) t) ^ 2 =
      superExactShiftPow ε (-p) t := by
  have hbase_pos : 0 < ε + t := by positivity
  rw [superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := -(p / 2)) hε ht.le,
    superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := -p) hε ht.le]
  calc
    ((ε + t) ^ (-(p / 2))) ^ 2
        = (ε + t) ^ (-(p / 2) + -(p / 2)) := by
            rw [pow_two, ← Real.rpow_add hbase_pos]
    _ = (ε + t) ^ (-p) := by ring_nf
end DeGiorgi
