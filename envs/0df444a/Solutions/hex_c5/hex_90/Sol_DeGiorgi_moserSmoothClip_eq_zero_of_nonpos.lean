-- Prove2me | solution 1 for DeGiorgi.moserSmoothClip_eq_zero_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:35:33.074447+00:00
-- url     : https://prove2.me/submissions/95d4e6a5-faf5-4718-a394-8a3bfe05b984

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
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
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht : t ≤ 0) :
    moserSmoothClip ε N t = 0 := by
  have hσ₀ : Real.smoothTransition (t / ε) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [div_eq_mul_inv]
    exact mul_nonpos_of_nonpos_of_nonneg ht (inv_nonneg.mpr hε.le)
  have hσ₁ : Real.smoothTransition (N + 1 - t) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  simp [moserSmoothClip, hσ₀, hσ₁]
end DeGiorgi
