-- Prove2me | solution 1 for DeGiorgi.moserExactReg_energy_mainBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:53:49.736767+00:00
-- url     : https://prove2.me/submissions/813bd077-b18d-4c2c-825f-0e48ed77b661

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
import Theorems.hex_3c.hex_53.Thm_DeGiorgi_moser_regularized_energy_bound
import Theorems.hex_4c.hex_ec.Thm_DeGiorgi_moserEpsSeq_pos


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p ρ Cη N : ℝ}
    (hp : 1 < p)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hN : 0 ≤ N)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ)
    (hqual :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) ρ)),
        x ∈ tsupport η → max (u x) 0 < N)
    (hpInt : ∀ n,
      IntegrableOn (fun x => (moserEpsSeq n + |max (u x) 0|) ^ p)
        (Metric.ball (0 : E) ρ) volume) :
    ∀ n,
      let hwReg :=
        moserExactRegPowerCutoffWitness (d := d) (u := u) (η := η)
          (ε := moserEpsSeq n) (N := N) (p := p) (Cη := Cη)
          (moserEpsSeq_pos n) hN hu1 hη hη_bound hη_grad_bound
      ∫ x in Metric.ball (0 : E) ρ, ‖hwReg.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (p - 1)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) ρ, (moserEpsSeq n + |max (u x) 0|) ^ p ∂volume := by
  intro n
  exact
    moser_regularized_energy_bound
      (d := d) (A := A) (u := u) (η := η) (p := p) (ρ := ρ)
      (Cη := Cη) (ε := moserEpsSeq n) (N := N)
      (hp := hp) (hρ := hρ) (hρ1 := hρ1) (hε := moserEpsSeq_pos n) (hN := hN)
      (hsub := hsub) (hu1 := hu1) (hη := hη) (hη_nonneg := hη_nonneg)
      (hη_bound := hη_bound) (hη_grad_bound := hη_grad_bound)
      (hη_sub_ball := hη_sub_ball) (hqual := hqual) (hpInt := hpInt n)
end DeGiorgi
