-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_phiHat_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:17:50.505578+00:00
-- url     : https://prove2.me/submissions/ae0ab684-d347-4c84-8153-0f57eb6507b7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f1.hex_13.Thm_Auto_aux_norm_le_wienerEnvelope
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (phi phiHat : ℝ → ℂ) (hphi : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi) : Continuous phiHat := by
  rw [hphiHat]
  change Continuous (VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) phi)
  apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
  · fun_prop
  · refine hphi.2.mono hphi.1.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (aux_wienerEnvelope_nonneg hphi.1 zero_le_one x)]
    exact aux_norm_le_wienerEnvelope hphi.1 zero_le_one x
end Auto
