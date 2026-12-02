-- Prove2me | solution 1 for DeGiorgi.aestronglyMeasurable_bilinFormIntegrandOfCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:49:41.255654+00:00
-- url     : https://prove2.me/submissions/21fdbc90-8d29-461f-9fe3-7739bd22f876

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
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
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) :
    AEStronglyMeasurable (bilinFormIntegrandOfCoeff A hu hv) (volume.restrict Ω) := by
  have hF_aemeas :
      AEMeasurable
        (fun x => ∑ i : Fin d, (∑ j : Fin d, A.a x i j * hu.weakGrad x j) * hv.weakGrad x i)
        (volume.restrict Ω) := by
    have hsum :
        AEMeasurable
          (∑ i : Fin d, fun x => (∑ j : Fin d, A.a x i j * hu.weakGrad x j) * hv.weakGrad x i)
          (volume.restrict Ω) := by
      refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun i x => (∑ j : Fin d, A.a x i j * hu.weakGrad x j) * hv.weakGrad x i) ?_
      intro i _
      have hrow :
          AEMeasurable (fun x => ∑ j : Fin d, A.a x i j * hu.weakGrad x j)
            (volume.restrict Ω) := by
        have hrow_sum :
            AEMeasurable (∑ j : Fin d, fun x => A.a x i j * hu.weakGrad x j)
              (volume.restrict Ω) := by
          refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d)))
            (f := fun j x => A.a x i j * hu.weakGrad x j) ?_
          intro j _
          exact (A.measurable_apply i j).aemeasurable.mul
            (hu.weakGrad_component_memLp j).aemeasurable
        convert hrow_sum using 1
        ext x
        simp
      exact hrow.mul (hv.weakGrad_component_memLp i).aemeasurable
    convert hsum using 1
    ext x
    simp
  have hscalar : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := by
    intro a b
    simpa using (RCLike.inner_apply' a b)
  refine hF_aemeas.aestronglyMeasurable.congr ?_
  filter_upwards with x
  simp only [bilinFormIntegrandOfCoeff, PiLp.inner_apply, matMulE_apply, Matrix.mulVec,
    dotProduct, hscalar]
end DeGiorgi
