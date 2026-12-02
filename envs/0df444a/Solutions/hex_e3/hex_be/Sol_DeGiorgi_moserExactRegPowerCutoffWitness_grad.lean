-- Prove2me | solution 1 for DeGiorgi.moserExactRegPowerCutoffWitness_grad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:23.815798+00:00
-- url     : https://prove2.me/submissions/a1f3e2c2-b8d8-4761-b47b-d9a93c0bf4cc

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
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
    {u η : E → ℝ} {ε N p Cη : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (x : E) (i : Fin d) :
    (moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
      (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound).weakGrad x i =
      η x * deriv (moserExactRegPow ε N p) (max (u x) 0) *
        (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x i +
      (fderiv ℝ η x) (EuclideanSpace.single i 1) *
        moserExactRegPow ε N p (max (u x) 0) := by
  simp only [moserExactRegPowerCutoffWitness, moserExactRegPosPartWitness, moserPosPartWitnessUnitBall,
    MemW1pWitness.mul_smooth_bounded, MemW1pWitness.comp_smooth_bounded,
    WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  ring
end DeGiorgi
