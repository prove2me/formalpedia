-- Prove2me | solution 1 for Auto.fourScaleGaussianKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:48:32.367569+00:00
-- url     : https://prove2.me/submissions/26105b24-228c-47be-b966-d6330bf392ed

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
public import Theorems.hex_d5.hex_82.Thm_Auto_gaussianBumpDecomposition
public import Theorems.hex_f2.hex_f8.Thm_Auto_aux_fourScaleGaussian_memW0_neg
public import Theorems.hex_13.hex_7d.Thm_Auto_aux_fourScaleGaussian_varRho0_rescale
public import Theorems.hex_11.hex_e6.Thm_Auto_aux_fourScaleGaussian_varRho1_rescale
public import Theorems.hex_f4.hex_fd.Thm_Auto_aux_fourScaleGaussian_varRho2_rescale
public import Theorems.hex_8b.hex_c6.Thm_Auto_aux_fourScaleGaussian_t_lower_bound
public import Theorems.hex_7f.hex_10.Thm_Auto_aux_fourScaleGaussian_normalized_parameters
public import Theorems.hex_b8.hex_6c.Thm_Auto_aux_fourScaleGaussian_assemble
public import Theorems.hex_fa.hex_de.Thm_Auto_aux_fourScaleGaussian_gaussian_component_rescale
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_84.hex_87.Thm_Auto_aux_fourScaleGaussian_second_component_rescale

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (phi phiHat : ℝ → ℂ) (hphiW0 : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi) (hc : 0 < c)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    (hphi : ContDiff ℝ N phiHat)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ)
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus ∧
      lambdaPlus ≤ muPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu) ∧
      ∀ x : ℝ, ‖fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
        c * C_fourScaleGaussianKernel N *
          (scaledBracketBump N lambdaMinus x + scaledBracketBump N lambdaPlus x) := by
  rcases hscales with ⟨hscale0, hscale1, hscale2⟩
  let betaMinus : ℝ := muMinus * Real.sqrt |nu| / lambdaMinus
  let beta : ℝ := muMinus * Real.sqrt |nu| / lambdaPlus
  let a : ℝ := lambdaMinus / lambdaPlus
  let t : ℝ := Real.sqrt (muPlus ^ 2 - muMinus ^ 2) / lambdaPlus
  rcases aux_fourScaleGaussian_normalized_parameters
    hmuMinus hlambdaMinus hlambdaPlus hscale0 hscale1 hnu with
    ⟨hbetaMinus0, hbetaMinusOne, hbeta0, hbetaOne, hbetaPos, hbetaLeA, haOne⟩
  have hbetaMinus0' : 0 ≤ betaMinus := by simpa only [betaMinus] using hbetaMinus0
  have hbetaMinusOne' : betaMinus ≤ 1 := by simpa only [betaMinus] using hbetaMinusOne
  have hbeta0' : 0 ≤ beta := by simpa only [beta] using hbeta0
  have hbetaOne' : beta ≤ 1 := by simpa only [beta] using hbetaOne
  have hbetaPos' : 0 < beta := by simpa only [beta] using hbetaPos
  have hbetaLeA' : beta ≤ a := by simpa only [beta, a] using hbetaLeA
  have haOne' : a ≤ 1 / 2 := by simpa only [a] using haOne
  have ht : Real.sqrt 3 / 2 ≤ t := by
    simpa only [t] using
      aux_fourScaleGaussian_t_lower_bound hmuMinus hmuPlus hlambdaMinus hlambdaPlus
        hscale0 hscale1 hscale2
  obtain ⟨h0rawMem, h0rawBound⟩ := aux_fourScaleGaussian_gaussian_component_rescale c N hN phiHat hc
    betaMinus lambdaMinus hbetaMinus0' hbetaMinusOne' hlambdaMinus hphi hsupp hphiBound
  obtain ⟨h1rawMem, h1rawBound⟩ := aux_fourScaleGaussian_gaussian_component_rescale c N hN phiHat hc
    beta lambdaPlus hbeta0' hbetaOne' hlambdaPlus hphi hsupp hphiBound
  obtain ⟨h2rawMem, h2rawBound⟩ := aux_fourScaleGaussian_second_component_rescale c N hN phiHat hc
    beta a t nu lambdaPlus hbetaPos' hbetaLeA' haOne' ht hnu hplateau hphi hsupp hphiBound
      hlambdaPlus
  have h0eq := aux_fourScaleGaussian_varRho0_rescale phiHat muMinus lambdaMinus nu hlambdaMinus.ne'
  have h1eq := aux_fourScaleGaussian_varRho1_rescale phiHat muMinus lambdaPlus nu hlambdaPlus.ne'
  have h2eq := aux_fourScaleGaussian_varRho2_rescale
    phiHat muMinus muPlus lambdaMinus lambdaPlus nu hlambdaPlus.ne'
  let A : ℝ := c * (2 * C_smoothDecay2 N *
    max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate N))
  let B : ℝ := c * ((2 : ℝ) ^ N *
    max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate N))
  have h0mem : MemW0 (fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu) := by
    rw [h0eq]
    exact h0rawMem
  have h1mem : MemW0 (fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu) := by
    rw [h1eq]
    exact aux_fourScaleGaussian_memW0_neg _ h1rawMem
  have h2mem :
      MemW0 (fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu) := by
    rw [h2eq]
    exact h2rawMem
  have h0bound (x : ℝ) :
      ‖fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu x‖ ≤
        A * scaledBracketBump N lambdaMinus x := by
    rw [h0eq]
    simpa only [A] using h0rawBound x
  have h1bound (x : ℝ) :
      ‖fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu x‖ ≤
        A * scaledBracketBump N lambdaPlus x := by
    rw [h1eq]
    simpa only [A, beta, norm_neg] using h1rawBound x
  have h2bound (x : ℝ) :
      ‖fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
        B * scaledBracketBump N lambdaPlus x := by
    rw [h2eq]
    simpa only [B] using h2rawBound x
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    apply mul_nonneg hc.le
    apply mul_nonneg (by positivity)
    exact (aux_C_secondGaussianEstimate_nonneg 0).trans
      (le_max_left (C_secondGaussianEstimate 0) (C_secondGaussianEstimate N))
  have hdecompEq := (gaussianBumpDecomposition phi phiHat hphiW0 hphiHat hsupp hplateau
    hmuMinus hmuPlus hlambdaMinus hlambdaPlus ⟨hscale0, hscale1, hscale2⟩ hnu).2
  have hdecomp : ∀ x : ℝ,
      fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu x =
        (fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu x +
          fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu x) +
            fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu x := by
    intro x
    simpa only [Pi.add_apply] using congrFun hdecompEq x
  obtain ⟨hmem, hbound⟩ := aux_fourScaleGaussian_assemble
    (fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu)
    (fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu)
    (fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu)
    (fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu)
    A B hBnonneg
    (scaledBracketBump N lambdaMinus) (scaledBracketBump N lambdaPlus)
    (fun x => aux_scaledBracketBump_nonneg N hlambdaMinus x)
    hdecomp h0mem h1mem h2mem h0bound h1bound h2bound
  refine ⟨hmem, ?_⟩
  intro x
  calc
    ‖fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
        (A + B) * (scaledBracketBump N lambdaMinus x + scaledBracketBump N lambdaPlus x) :=
      hbound x
    _ = c * C_fourScaleGaussianKernel N *
        (scaledBracketBump N lambdaMinus x + scaledBracketBump N lambdaPlus x) := by
      rw [C_fourScaleGaussianKernel]
      dsimp [A, B]
      ring
end Auto
