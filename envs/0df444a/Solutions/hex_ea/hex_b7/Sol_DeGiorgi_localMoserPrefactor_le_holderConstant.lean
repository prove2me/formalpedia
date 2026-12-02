-- Prove2me | solution 1 for DeGiorgi.localMoserPrefactor_le_holderConstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:37.330177+00:00
-- url     : https://prove2.me/submissions/e0141d36-914e-4964-8fbd-6686d2c66d57

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_7f.hex_9b.Thm_DeGiorgi_one_le_localMoserPrefactor_base
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_4d.hex_88.Thm_DeGiorgi_localMoserBase_nonneg
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_77.hex_72.Thm_DeGiorgi_one_le_C_weakHarnack_of
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    {p₀ : ℝ} (hp₀ : 1 < p₀) :
    localMoserPrefactor (d := d) p₀ ≤ C_holder_Moser d / 64 := by
  let B : ℝ := C_Moser d * (2 : ℝ) ^ (d : ℝ)
  have hp₀_pos : 0 < p₀ := lt_trans zero_lt_one hp₀
  have hB_one : 1 ≤ B := one_le_localMoserPrefactor_base (d := d)
  have hroot_le : B ^ ((1 : ℝ) / p₀) ≤ B := by
    refine Real.rpow_le_self_of_one_le hB_one ?_
    have hp₀_ge : 1 ≤ p₀ := le_of_lt hp₀
    have hp₀_ne : p₀ ≠ 0 := hp₀_pos.ne'
    field_simp [hp₀_ne]
    linarith
  have hB_nonneg : 0 ≤ B := by
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) hB_one
  have hB_le : B ≤ C_holder_Moser d / 64 := by
    unfold C_holder_Moser B
    have hlocal_nonneg : 0 ≤ C_Moser d * (((d : ℝ) - 1) ^ (d : ℝ)) * ((4 : ℝ) ^ (d : ℝ)) := by
      exact localMoserBase_nonneg (d := d)
    have hweak_nonneg : 0 ≤ C_weakHarnack_of d * (d : ℝ) ^ (d : ℝ) := by
      refine mul_nonneg ?_ ?_
      · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_weakHarnack_of (d := d))
      · exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ d) _
    nlinarith [abs_nonneg (C_harnack d), hlocal_nonneg, hB_nonneg, hweak_nonneg]
  simpa [localMoserPrefactor, B] using hroot_le.trans hB_le
end DeGiorgi
