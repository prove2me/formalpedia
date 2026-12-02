-- Prove2me | solution 1 for DeGiorgi.local_ae_bound_on_halfBall_of_subsolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:35.684476+00:00
-- url     : https://prove2.me/submissions/d567ce1a-09aa-4944-9e1c-77dda99e8098

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Theorems.hex_ce.hex_ba.Thm_DeGiorgi_isSubsolution_restrict_ball__cebafe
import Theorems.hex_d5.hex_9a.Thm_DeGiorgi_affine_map_restrict_ball_radius
import Theorems.hex_1f.hex_e6.Thm_DeGiorgi_affine_scale_measure_ne_zero
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_23.hex_eb.Thm_DeGiorgi_linfty_subsolution_DeGiorgi_exists_threshold
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_3c.hex_fa.Thm_DeGiorgi_rescaleToUnitBall_isSubsolution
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
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R)
    (hball_sub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2))), max (u x) 0 ≤ lamStar := by
  let Aball : NormalizedEllipticCoeff d (Metric.ball x₀ R) :=
    ⟨A.1.restrict (Metric.ball_subset_closedBall.trans hball_sub), A.2⟩
  have hsub_ball : IsSubsolution Aball.1 u := by
    simpa [Aball] using
      isSubsolution_restrict_ball (d := d) (Ω := Metric.ball (0 : E) 1)
        Metric.isOpen_ball (c := x₀) (r := R) hR hball_sub hsub
  let huBall : MemW1pWitness 2 u (Metric.ball x₀ R) :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hball_sub)
  let huR := huBall.rescale_to_unitBall (d := d) (x₀ := x₀) (R := R) hR
  have hposInt_scaled :
      IntegrableOn
        (fun z => |max (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u z) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume := by
    simpa [IntegrableOn, huR, rescaleToUnitBall, pow_two] using huR.memLp.pos_part.integrable_sq
  have hsub_scaled :
      IsSubsolution
        (rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR Aball).1
        (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u) := by
    exact
      rescaleToUnitBall_isSubsolution (d := d) (x₀ := x₀) (R := R) hR Aball.1 hsub_ball
  obtain ⟨lamStar, hlam_pos, -, hbound_unit⟩ :=
    linfty_subsolution_DeGiorgi_exists_threshold (d := d) hd
      (rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR Aball).1
      (u := rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
      hsub_scaled hposInt_scaled
  let T : E → E := fun z => x₀ + R • z
  let hT : E ≃ₜ E :=
    (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addRight x₀)
  have hT_emb : MeasurableEmbedding T := by
    convert hT.toMeasurableEquiv.measurableEmbedding using 1
    ext z
    simp [hT, T, add_comm]
  have hbound_map :
      ∀ᵐ y ∂ Measure.map T (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        max (u y) 0 ≤ lamStar := by
    exact (hT_emb.ae_map_iff).2 (by simpa [T, rescaleToUnitBall] using hbound_unit)
  have hmap_half :
      Measure.map T (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) =
        ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) •
          (volume.restrict (Metric.ball x₀ (R / 2))) := by
    simpa [T, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      affine_map_restrict_ball_radius (d := d) (x₀ := x₀) (R := R) (ρ := (1 / 2 : ℝ)) hR
  rw [hmap_half] at hbound_map
  exact ⟨lamStar, hlam_pos,
    (Measure.ae_ennreal_smul_measure_iff
      (affine_scale_measure_ne_zero (d := d) (R := R) hR)).1 hbound_map⟩
end DeGiorgi
