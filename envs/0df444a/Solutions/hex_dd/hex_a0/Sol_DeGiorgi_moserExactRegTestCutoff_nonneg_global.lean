-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestCutoff_nonneg_global
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:18.443756+00:00
-- url     : https://prove2.me/submissions/e364aae7-70fa-4c0f-9f37-85d1bb31d562

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_3f.hex_8e.Thm_DeGiorgi_moserExactRegTestPow_nonneg_of_nonneg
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
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {ε N p : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N) (hp : 1 < p)
    (_hη_nonneg : ∀ x, 0 ≤ η x) :
    ∀ x, 0 ≤ moserExactRegTestCutoff η u ε N p x := by
  intro x
  dsimp [moserExactRegTestCutoff]
  have hψ_nonneg :
      0 ≤ moserExactRegTestPow ε N p (max (u x) 0) := by
    exact moserExactRegTestPow_nonneg_of_nonneg (ε := ε) (N := N) (p := p)
      hε hN (le_max_right _ _) hp
  have hEq :
      η x * (η x * moserExactRegTestPow ε N p (max (u x) 0)) =
        η x ^ 2 * moserExactRegTestPow ε N p (max (u x) 0) := by
    ring
  rw [hEq]
  exact mul_nonneg (sq_nonneg (η x)) hψ_nonneg
end DeGiorgi
