-- Prove2me | solution 1 for DeGiorgi.superExactPowerCutoff_tendsto_powerCutoffFwd_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:15:43.967168+00:00
-- url     : https://prove2.me/submissions/55be21d0-a8ca-41b1-973f-20c740830e9a

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Theorems.hex_a5.hex_e5.Thm_DeGiorgi_superExactShiftPow_tendsto_rpow_of_pos
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {p : ℝ} {x : E}
    (hux : 0 < u x) :
    Filter.Tendsto (fun n : ℕ => superExactPowerCutoff η u (superEpsSeq n) (p / 2) x)
      Filter.atTop (nhds (η x * |u x| ^ (p / 2))) := by
  have hpow :=
    superExactShiftPow_tendsto_rpow_of_pos (a := p / 2) (t := u x) hux
  have hmul :
      Filter.Tendsto (fun n : ℕ => η x * superExactShiftPow (superEpsSeq n) (p / 2) (u x))
        Filter.atTop (nhds (η x * (u x) ^ (p / 2))) := by
    exact Filter.Tendsto.const_mul (η x) hpow
  have hpow_eq : (u x) ^ (p / 2) = |u x| ^ (p / 2) := by
    rw [abs_of_pos hux]
  simpa [superExactPowerCutoff_eq_mul_shiftPow, hpow_eq] using hmul
end DeGiorgi
