-- Prove2me | solution 1 for Auto.gaussianBumpDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:42:17.665744+00:00
-- url     : https://prove2.me/submissions/f971249d-4b4a-4b1a-b5c4-422fde21bac1

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f6.hex_5d.Thm_Auto_aux_gaussianBumpDecomposition_phiHat_continuous
public import Theorems.hex_7d.hex_c1.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_continuous
public import Theorems.hex_ab.hex_50.Thm_Auto_aux_gaussianBumpDecomposition_varRho0Frequency_continuous
public import Theorems.hex_8c.hex_da.Thm_Auto_aux_gaussianBumpDecomposition_varRho1Frequency_continuous
public import Theorems.hex_d0.hex_78.Thm_Auto_aux_gaussianBumpDecomposition_varRho2Frequency_continuous
public import Theorems.hex_f5.hex_5f.Thm_Auto_aux_gaussianBumpDecomposition_lambdaMinus_pos
public import Theorems.hex_37.hex_a8.Thm_Auto_aux_gaussianBumpDecomposition_lambdaPlus_pos
public import Theorems.hex_e6.hex_2e.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_compactSupport
public import Theorems.hex_f7.hex_ff.Thm_Auto_aux_gaussianBumpDecomposition_varRho0Frequency_compactSupport
public import Theorems.hex_28.hex_59.Thm_Auto_aux_gaussianBumpDecomposition_varRho1Frequency_compactSupport
public import Theorems.hex_6d.hex_f6.Thm_Auto_aux_gaussianBumpDecomposition_varRho2Frequency_compactSupport
public import Theorems.hex_80.hex_43.Thm_Auto_aux_gaussianBumpDecomposition_fourierInv_continuous
public import Theorems.hex_9b.hex_37.Thm_Auto_aux_gaussianBumpDecomposition_frequency_decomposition
public import Theorems.hex_29.hex_d6.Thm_Auto_aux_gaussianBumpDecomposition_inverseFourier_add

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (phi phiHat : ℝ → ℂ) (hphi : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus) (_hmuPlus : 0 < muPlus)
    (_hlambdaMinus : 0 < lambdaMinus) (_hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    Continuous (fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu) ∧
      fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu =
        fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu +
          fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu +
            fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu := by
  have hphiCont : Continuous phiHat :=
    aux_gaussianBumpDecomposition_phiHat_continuous phi phiHat hphi hphiHat
  have hlambdaMinus : 0 < lambdaMinus :=
    aux_gaussianBumpDecomposition_lambdaMinus_pos hmuMinus hscales.1
  have hlambdaPlus : 0 < lambdaPlus :=
    aux_gaussianBumpDecomposition_lambdaPlus_pos hmuMinus ⟨hscales.1, hscales.2.1⟩
  have hrhoFreqCont : Continuous
      (fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) :=
    aux_gaussianBumpDecomposition_rhoFrequency_continuous phiHat hphiCont hplateau hmuMinus hscales
  have hrhoFreqSupp := aux_gaussianBumpDecomposition_rhoFrequency_compactSupport phiHat
    hlambdaMinus hlambdaPlus hsupp muMinus muPlus nu
  have hrhoFreqInt : Integrable
      (fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) :=
    hrhoFreqCont.integrable_of_hasCompactSupport hrhoFreqSupp
  have h0Cont :=
    aux_gaussianBumpDecomposition_varRho0Frequency_continuous phiHat hphiCont muMinus lambdaMinus nu
  have h0Supp :=
    aux_gaussianBumpDecomposition_varRho0Frequency_compactSupport
      phiHat hlambdaMinus hsupp muMinus nu
  have h0Int : Integrable (fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu) :=
    h0Cont.integrable_of_hasCompactSupport h0Supp
  have h1Cont :=
    aux_gaussianBumpDecomposition_varRho1Frequency_continuous phiHat hphiCont muMinus lambdaPlus nu
  have h1Supp :=
    aux_gaussianBumpDecomposition_varRho1Frequency_compactSupport
      phiHat hlambdaPlus hsupp muMinus nu
  have h1Int : Integrable (fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu) :=
    h1Cont.integrable_of_hasCompactSupport h1Supp
  have h2Cont : Continuous
      (fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) :=
    aux_gaussianBumpDecomposition_varRho2Frequency_continuous
      phiHat hphiCont hplateau hmuMinus hscales
  have h2Supp :=
    aux_gaussianBumpDecomposition_varRho2Frequency_compactSupport
      phiHat hlambdaMinus hlambdaPlus hsupp
      muMinus muPlus nu
  have h2Int : Integrable
      (fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) :=
    h2Cont.integrable_of_hasCompactSupport h2Supp
  refine ⟨?_, ?_⟩
  · simpa only [fourScaleGaussianRho] using
      aux_gaussianBumpDecomposition_fourierInv_continuous _ hrhoFreqInt
  · have hfreq :=
      aux_gaussianBumpDecomposition_frequency_decomposition phiHat hmuMinus hscales hnu
    change FourierTransformInv.fourierInv
        (fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) =
      FourierTransformInv.fourierInv
        (fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu) +
        FourierTransformInv.fourierInv
          (fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu) +
          FourierTransformInv.fourierInv
            (fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu)
    rw [hfreq]
    calc
      FourierTransformInv.fourierInv
          (fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu +
            fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu +
              fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) =
          FourierTransformInv.fourierInv
            (fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu +
              fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu) +
            FourierTransformInv.fourierInv
              (fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) :=
        aux_gaussianBumpDecomposition_inverseFourier_add _ _ (h0Int.add h1Int) h2Int
      _ = _ := by
        rw [aux_gaussianBumpDecomposition_inverseFourier_add _ _ h0Int h1Int]
end Auto
