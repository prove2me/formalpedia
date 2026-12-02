-- Prove2me | solution 1 for DeGiorgi.superPowerCutoff_neg_eq_fwd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:17:37.775723+00:00
-- url     : https://prove2.me/submissions/41826eac-4864-427a-8554-cae3f3ec98b5

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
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
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {p : ℝ}
    (hu_pos : ∀ x, 0 < u x) :
    superPowerCutoff (d := d) η u (-p) = superPowerCutoffFwd (d := d) η u p := by
  funext x
  have hux_pos : 0 < u x := hu_pos x
  have hux_inv_pos : 0 < (u x)⁻¹ := inv_pos.mpr hux_pos
  have hpow :
      |(u x)⁻¹| ^ (-p / 2 : ℝ) = |u x| ^ (p / 2) := by
    rw [abs_of_pos hux_inv_pos, abs_of_pos hux_pos]
    rw [show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg hux_inv_pos.le]
    rw [Real.inv_rpow hux_pos.le]
    simp
  calc
    superPowerCutoff (d := d) η u (-p) x
        = η x * |(u x)⁻¹| ^ (-p / 2 : ℝ) := by
            simp [superPowerCutoff]
    _ = η x * |u x| ^ (p / 2) := by rw [hpow]
    _ = superPowerCutoffFwd (d := d) η u p x := by
          simp [superPowerCutoffFwd]
end DeGiorgi
