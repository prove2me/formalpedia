-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.hMultiplier_diagonal_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:10:31.211393+00:00
-- url     : https://prove2.me/submissions/1bf3995b-67d6-42e2-bba0-5f7dfd50b9ff

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_6c.hex_e0.Thm_Auto_aux_tensor_line_differentiable
public import Theorems.hex_91.hex_3e.Thm_Auto_aux_sMultiplier_differentiable
public import Theorems.hex_c5.hex_33.Thm_Auto_aux_gammaGaussian_diagonal_differentiable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution {n : ℕ} (gamma : GeometricParameters n)
    (i : Fin gamma.k) (j : ℤ) (v : ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun t : ℝ => hMultiplier gamma i j (v.1 + t, v.2 + t)) 0 := by
  have hs0 : DifferentiableAt ℝ (sMultiplier gamma i j) v.1 :=
    (aux_sMultiplier_differentiable gamma i j).differentiableAt
  have hs1 : DifferentiableAt ℝ (sMultiplier gamma i j) v.2 :=
    (aux_sMultiplier_differentiable gamma i j).differentiableAt
  have htensor : DifferentiableAt ℝ (fun t : ℝ =>
      sMultiplier gamma i j (v.1 + t) * sMultiplier gamma i j (v.2 + t)) 0 :=
    aux_tensor_line_differentiable hs0 hs1
  have hprev := aux_gammaGaussian_diagonal_differentiable gamma i (j - 1) v
  have hcurr := aux_gammaGaussian_diagonal_differentiable gamma i j v
  have hgauss : DifferentiableAt ℝ (fun t : ℝ =>
      gaussianDifference gamma i j (v.1 + t, v.2 + t)) 0 := by
    change DifferentiableAt ℝ
      ((fun t : ℝ => gammaGaussian gamma i (j - 1) (v.1 + t, v.2 + t)) -
        fun t : ℝ => gammaGaussian gamma i j (v.1 + t, v.2 + t)) 0
    exact hprev.sub hcurr
  change DifferentiableAt ℝ
    ((fun t : ℝ => sMultiplier gamma i j (v.1 + t) * sMultiplier gamma i j (v.2 + t)) -
      fun t : ℝ => gaussianDifference gamma i j (v.1 + t, v.2 + t)) 0
  exact htensor.sub hgauss
end Auto.aux_caseTwo.ScratchCase2Fourier
