-- Prove2me | solution 1 for DeGiorgi.superExactShiftPow_le_inv_rpow_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:15:29.964031+00:00
-- url     : https://prove2.me/submissions/10a65963-43a8-4c6d-a398-75bd232f67a5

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
    {ε q t : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) (ht : 0 < t) :
    superExactShiftPow ε (-q) t ≤ |t⁻¹| ^ q := by
  rw [superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := -q) hε ht.le]
  have hle : (ε + t) ^ (-q) ≤ t ^ (-q) := by
    exact Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
  have heq : t ^ (-q) = |t⁻¹| ^ q := by
    rw [abs_of_pos (inv_pos.mpr ht)]
    rw [show (-q : ℝ) = -q by ring, Real.rpow_neg ht.le]
    rw [Real.inv_rpow ht.le]
  exact hle.trans_eq heq
end DeGiorgi
