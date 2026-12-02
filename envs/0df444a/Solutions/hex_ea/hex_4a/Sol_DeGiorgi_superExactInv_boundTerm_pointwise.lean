-- Prove2me | solution 1 for DeGiorgi.superExactInv_boundTerm_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:11:25.36637+00:00
-- url     : https://prove2.me/submissions/5f435dc2-7055-44e8-bd23-11b99a3ca057

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_db.hex_89.Thm_DeGiorgi_superExactShiftPow_nonneg
import Theorems.hex_55.hex_c9.Thm_DeGiorgi_superExactInv_test_ratio_of_pos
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
    {u η : E → ℝ} {ε p Cη : ℝ} {x : E}
    (hε : 0 < ε) (hp : 0 < p)
    (hCη_nonneg : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hux : 0 < u x) :
    ‖fderiv ℝ η x‖ ^ 2 *
        (|superExactShiftPow ε (-(1 + p)) (u x)| ^ 2 /
          (-(deriv (superExactShiftReg ε (-(1 + p))) (u x)))) ≤
      Cη ^ 2 * (superExactShiftPow ε (-p) (u x) / (1 + p)) := by
  have hgrad_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
    exact sq_le_sq.mpr (by
      simp [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη_nonneg, hη_grad_bound x])
  have hratio :
      |superExactShiftPow ε (-(1 + p)) (u x)| ^ 2 /
          (-(deriv (superExactShiftReg ε (-(1 + p))) (u x))) =
        superExactShiftPow ε (-p) (u x) / (1 + p) := by
    exact superExactInv_test_ratio_of_pos (u := u) (ε := ε) (p := p) (x := x) hε hp hux
  have hpow_nonneg : 0 ≤ superExactShiftPow ε (-p) (u x) :=
    superExactShiftPow_nonneg (ε := ε) (a := -p) hε
  rw [hratio]
  exact mul_le_mul_of_nonneg_right hgrad_sq_le
    (div_nonneg hpow_nonneg (by linarith : 0 ≤ 1 + p))
end DeGiorgi
