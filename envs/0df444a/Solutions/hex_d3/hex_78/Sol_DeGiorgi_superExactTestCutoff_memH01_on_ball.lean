-- Prove2me | solution 1 for DeGiorgi.superExactTestCutoff_memH01_on_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:17:31.327887+00:00
-- url     : https://prove2.me/submissions/34799f2e-76b9-4518-baaa-f7e6f1b412ee

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_17.hex_72.Thm_DeGiorgi_superExactTestCutoff_tsupport_subset
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_00.hex_5e.Thm_DeGiorgi_hasCompactSupport_of_tsupport_subset_ball
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_98.hex_20.Thm_DeGiorgi_memW01p_of_memW1p_of_tsupport_subset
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
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {ε a s Cη : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    MemH01 (superExactTestCutoff η u ε a) (Metric.ball (0 : E) s) := by
  let Ω : Set E := Metric.ball (0 : E) s
  let hwBig : MemW1pWitness 2 (superExactTestCutoff η u ε a) (Metric.ball (0 : E) 1) :=
    superExactTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (s := s) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_sub_ball
  let hw : MemW1pWitness 2 (superExactTestCutoff η u ε a) Ω :=
    hwBig.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  have hv_support : tsupport (superExactTestCutoff η u ε a) ⊆ Ω := by
    exact
      superExactTestCutoff_tsupport_subset (d := d) (u := u) (η := η) (ε := ε) (a := a)
        hη_sub_ball
  have hv_compact : HasCompactSupport (superExactTestCutoff η u ε a) :=
    hasCompactSupport_of_tsupport_subset_ball hv_support
  have hvW1 : MemW1p (ENNReal.ofReal (2 : ℝ))
      (superExactTestCutoff η u ε a) Ω := by
    simpa [Ω] using hw.memW1p
  have hvW01_real : MemW01p (ENNReal.ofReal (2 : ℝ))
      (superExactTestCutoff η u ε a) Ω := by
    exact
      memW01p_of_memW1p_of_tsupport_subset
        (d := d) Metric.isOpen_ball (p := (2 : ℝ)) (by norm_num)
        hvW1 hv_compact hv_support
  simpa [Ω] using hvW01_real
end DeGiorgi
