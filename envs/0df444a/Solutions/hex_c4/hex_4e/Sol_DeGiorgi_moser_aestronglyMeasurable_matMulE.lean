-- Prove2me | solution 1 for DeGiorgi.moser_aestronglyMeasurable_matMulE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:03.252159+00:00
-- url     : https://prove2.me/submissions/9aa3811e-4e0b-4f15-a892-8c8cc13b45b7

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_c2.hex_a4.Thm_DeGiorgi_EllipticCoeff_measurable_apply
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
    {Ω : Set E}
    (A : EllipticCoeff d Ω)
    {G : E → E}
    (hG : AEStronglyMeasurable G (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x => matMulE (A.a x) (G x)) (volume.restrict Ω) := by
  have hG_ofLp_cont : Continuous (fun y : E => (WithLp.ofLp y : Fin d → ℝ)) := by
    simpa using (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
  have hG_ofLp :
      AEStronglyMeasurable (fun x => (G x).ofLp) (volume.restrict Ω) :=
    hG_ofLp_cont.comp_aestronglyMeasurable hG
  have hmulVec :
      AEMeasurable (fun x => Matrix.mulVec (A.a x) (G x).ofLp) (volume.restrict Ω) := by
    refine aemeasurable_pi_lambda _ ?_
    intro i
    have hmeas_sum :
        AEMeasurable
          (∑ j : Fin d, fun x => A.a x i j * (G x).ofLp j)
          (volume.restrict Ω) := by
      refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun j x => A.a x i j * (G x).ofLp j) ?_
      intro j _
      have hGj : AEMeasurable (fun x => (G x).ofLp j) (volume.restrict Ω) := by
        simpa using
          (Continuous.comp_aestronglyMeasurable (continuous_apply j) hG_ofLp).aemeasurable
      exact (A.measurable_apply i j).aemeasurable.mul hGj
    convert hmeas_sum using 1
    ext x
    simp [Matrix.mulVec, dotProduct]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable
    hmulVec.aestronglyMeasurable
end DeGiorgi
