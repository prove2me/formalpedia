-- Prove2me | solution 1 for DeGiorgi.moserRegTestCutoff_memH01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:49:38.100347+00:00
-- url     : https://prove2.me/submissions/20775f72-4d4a-4b93-857c-bc14ffc4cf71

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Theorems.hex_fa.hex_37.Thm_DeGiorgi_moserRegTestCutoff_tsupport_subset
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
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {s ε N p Cη : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) (hN : 0 ≤ N) (_hp : 1 < p)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    MemH01 (moserRegTestCutoff η u ε N p) (Metric.ball (0 : E) s) := by
  let hwTest := moserRegTestCutoffWitness (d := d) (p := p) hs hs1 hε hN hu1 hη hη_bound hη_grad_bound
  have hv_support : tsupport (moserRegTestCutoff η u ε N p) ⊆ Metric.ball (0 : E) s :=
    moserRegTestCutoff_tsupport_subset (d := d) hη_sub_ball
  have hv_compact : HasCompactSupport (moserRegTestCutoff η u ε N p) :=
    hasCompactSupport_of_tsupport_subset_ball hv_support
  have hv_memW01p : MemW01p (ENNReal.ofReal (2 : ℝ)) (moserRegTestCutoff η u ε N p)
      (Metric.ball (0 : E) s) :=
    memW01p_of_memW1p_of_tsupport_subset Metric.isOpen_ball (by norm_num : (1 : ℝ) < 2)
      (by simpa using hwTest.memW1p) hv_compact hv_support
  simpa using hv_memW01p
end DeGiorgi
