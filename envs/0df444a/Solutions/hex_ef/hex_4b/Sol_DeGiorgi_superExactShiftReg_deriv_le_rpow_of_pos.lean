-- Prove2me | solution 1 for DeGiorgi.superExactShiftReg_deriv_le_rpow_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:15:39.564783+00:00
-- url     : https://prove2.me/submissions/af2ae74f-751d-4fd6-b8b6-d5bb474baf92

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
namespace DeGiorgi
theorem _root_.solution
    {ε a t : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t) :
    deriv (superExactShiftReg ε a) t ≤ a * |t| ^ (a - 1) := by
  have hderiv :
      deriv (superExactShiftReg ε a) t =
        a * (ε + t) ^ (a - 1) := by
    rw [superExactShiftReg_deriv_eq_shifted (ε := ε) (a := a) hε ht]
  have hpow_le : (ε + t) ^ (a - 1) ≤ t ^ (a - 1) := by
    exact Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
  calc
    deriv (superExactShiftReg ε a) t = a * (ε + t) ^ (a - 1) := hderiv
    _ ≤ a * t ^ (a - 1) := by
          exact mul_le_mul_of_nonneg_left hpow_le ha
    _ = a * |t| ^ (a - 1) := by rw [abs_of_pos ht]
end DeGiorgi
