-- Prove2me | solution 1 for DeGiorgi.le_essInf_halfBall_of_ae_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:36.94519+00:00
-- url     : https://prove2.me/submissions/63e9fc5b-e726-445e-93bd-24af39a8eec5

import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Compact
import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_be.hex_19.Thm_DeGiorgi_restrict_ball_ne_zero
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
set_option maxHeartbeats 5000000
set_option maxHeartbeats 5000000
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {c C : ℝ}
    (hlow : ∀ᵐ x ∂μhalf, c ≤ u x)
    (hupp : ∀ᵐ x ∂μhalf, u x ≤ C) :
    c ≤ essInf u μhalf := by
  rw [essInf_eq_sSup]
  refine le_csSup ?_ ?_
  · refine ⟨C, ?_⟩
    intro a ha
    have ha_ae : ∀ᵐ x ∂μhalf, a ≤ u x := by
      rw [ae_iff]
      simpa [not_le] using ha
    have hconst : ∀ᵐ x ∂μhalf, a ≤ C := by
      filter_upwards [ha_ae, hupp] with x hax hxu
      linarith
    by_contra hAC
    have hfalse : ∀ᵐ x ∂μhalf, False := by
      filter_upwards [hconst] with x hx
      linarith
    rw [ae_iff] at hfalse
    have hzero : μhalf Set.univ = 0 := by
      simpa using hfalse
    exact
      (restrict_ball_ne_zero (c := (0 : E)) (r := (1 / 2 : ℝ)) (by norm_num))
        (Measure.measure_univ_eq_zero.mp hzero)
  · have hlow' := hlow
    rw [ae_iff] at hlow'
    simpa [not_le] using hlow'
end DeGiorgi
