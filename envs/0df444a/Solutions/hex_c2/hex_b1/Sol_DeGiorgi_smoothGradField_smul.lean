-- Prove2me | solution 1 for DeGiorgi.smoothGradField_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:55:21.173089+00:00
-- url     : https://prove2.me/submissions/2f0829d6-6ee6-47d2-b1a3-c905e042baf5

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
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
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    (c : ℝ) {u : E → ℝ} :
    smoothGradField (fun x => c * u x) =
      fun x => c • smoothGradField u x := by
  ext x i
  have hfd : fderiv ℝ (fun y => c * u y) x = c • fderiv ℝ u x := by
    change fderiv ℝ (c • u) x = c • fderiv ℝ u x
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := u) c) x
  simpa [smoothGradField, PiLp.toLp_apply] using
    congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hfd
end DeGiorgi
