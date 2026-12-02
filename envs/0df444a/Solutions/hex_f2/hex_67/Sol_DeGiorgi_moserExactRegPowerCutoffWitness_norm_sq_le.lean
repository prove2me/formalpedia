-- Prove2me | solution 1 for DeGiorgi.moserExactRegPowerCutoffWitness_norm_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:17.23319+00:00
-- url     : https://prove2.me/submissions/1237bbf6-5150-49fc-a9b1-0c6b15b8775b

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_e3.hex_be.Thm_DeGiorgi_moserExactRegPowerCutoffWitness_grad
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_25.hex_c3.Thm_DeGiorgi_moserFderivVec_apply
import Theorems.hex_25.hex_6f.Thm_DeGiorgi_moser_norm_fderivVec_eq_norm_fderiv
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
    (x : E) :
    ‖(moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
      (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound).weakGrad x‖ ^ 2 ≤
      2 * (η x ^ 2 * (deriv (moserExactRegPow ε N p) (max (u x) 0)) ^ 2 *
        ‖(moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x‖ ^ 2) +
      2 * (‖fderiv ℝ η x‖ ^ 2 *
        (moserExactRegPow ε N p (max (u x) 0)) ^ 2) := by
  have hterm : ∀ i : Fin d,
      (moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
        (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound).weakGrad x i ^ 2 ≤
      2 * (η x * deriv (moserExactRegPow ε N p) (max (u x) 0) *
        (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x i) ^ 2 +
      2 * ((fderiv ℝ η x) (EuclideanSpace.single i 1) *
        moserExactRegPow ε N p (max (u x) 0)) ^ 2 := by
    intro i
    rw [moserExactRegPowerCutoffWitness_grad (d := d) (u := u) (η := η) (ε := ε) (N := N)
      (p := p) (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound x i]
    nlinarith [sq_nonneg
      (η x * deriv (moserExactRegPow ε N p) (max (u x) 0) *
        (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x i -
        (fderiv ℝ η x) (EuclideanSpace.single i 1) *
          moserExactRegPow ε N p (max (u x) 0))]
  rw [EuclideanSpace.norm_eq (𝕜 := ℝ),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_eq (𝕜 := ℝ)
      ((moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [show ‖fderiv ℝ η x‖ ^ 2 = ∑ i : Fin d,
      ((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2 by
    rw [← moser_norm_fderivVec_eq_norm_fderiv (d := d) (η := η) (x := x),
      EuclideanSpace.norm_eq (𝕜 := ℝ),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
    simp_rw [Real.norm_eq_abs, sq_abs, moserFderivVec_apply]]
  calc
    ∑ i, (moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N)
          (p := p) (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound).weakGrad x i ^ 2
        ≤ ∑ i,
            (2 * (η x * deriv (moserExactRegPow ε N p) (max (u x) 0) *
              (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x i) ^ 2 +
            2 * ((fderiv ℝ η x) (EuclideanSpace.single i 1) *
              moserExactRegPow ε N p (max (u x) 0)) ^ 2) := by
            exact Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * (η x ^ 2 * deriv (moserExactRegPow ε N p) (max (u x) 0) ^ 2 *
          ∑ i, (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x i ^ 2) +
        2 * ((∑ i, ((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2) *
          moserExactRegPow ε N p (max (u x) 0) ^ 2) := by
          have : ∀ i : Fin d,
              2 * (η x * deriv (moserExactRegPow ε N p) (max (u x) 0) *
                (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x i) ^ 2 +
              2 * ((fderiv ℝ η x) (EuclideanSpace.single i 1) *
                moserExactRegPow ε N p (max (u x) 0)) ^ 2 =
              2 * (η x ^ 2 * deriv (moserExactRegPow ε N p) (max (u x) 0) ^ 2 *
                ((moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x i ^ 2)) +
              2 * (((fderiv ℝ η x) (EuclideanSpace.single i 1)) ^ 2 *
                moserExactRegPow ε N p (max (u x) 0) ^ 2) := by
            intro i
            ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [mul_comm, mul_left_comm, mul_assoc, ← Finset.mul_sum]
end DeGiorgi
