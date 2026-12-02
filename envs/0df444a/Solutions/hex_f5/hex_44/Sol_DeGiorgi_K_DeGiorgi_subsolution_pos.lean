-- Prove2me | solution 1 for DeGiorgi.K_DeGiorgi_subsolution_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:34:28.96935+00:00
-- url     : https://prove2.me/submissions/3947212e-86a1-4b51-9a89-8dc50ad649e2

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_c6.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_nonneg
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
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (A : EllipticCoeff d (Metric.ball (0 : E) 1)) :
    0 < K_DeGiorgi_subsolution d A := by
  rw [K_DeGiorgi_subsolution]
  have hnonneg :
      0 ≤ (C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2) := by
    have hratio_nonneg : 0 ≤ ellipticityRatio A + 1 := by
      linarith [A.ellipticityRatio_nonneg]
    have htmp_nonneg : 0 ≤ (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2 := by
      exact mul_nonneg hratio_nonneg (sq_nonneg _)
    have hfactor_nonneg : 0 ≤ 8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2 := by
      have h8_nonneg : (0 : ℝ) ≤ 8 := by norm_num
      simpa [mul_assoc] using mul_nonneg h8_nonneg htmp_nonneg
    exact mul_nonneg (sq_nonneg _) hfactor_nonneg
  linarith
end DeGiorgi
