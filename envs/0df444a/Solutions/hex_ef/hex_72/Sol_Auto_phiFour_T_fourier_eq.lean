-- Prove2me | solution 1 for Auto.phiFour_T_fourier_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:14.741471+00:00
-- url     : https://prove2.me/submissions/ed7c3cf9-b5bc-46c7-a85d-0d700b01feed

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_92.hex_e0.Thm_Auto_aux_TphiThree_aux_T_cast_eq
public import Theorems.hex_46.hex_64.Thm_Auto_phiFour_fourier_eq
public import Theorems.hex_10.hex_10.Thm_Auto_thetaTildeSchwartz_apply
public import Theorems.hex_88.hex_f1.Thm_Auto_phiFourSchwartz_apply
public import Theorems.hex_af.hex_5f.Thm_Auto_fourierDerivativeMul


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ)
    (xi : ℝ) :
    FourierTransform.fourier
      (fun x : ℝ =>
        ((Auto.aux_T
          (fun y : ℝ => windowBasedBumpFunctions.phiFour b k y) x : ℝ) : ℂ)) xi =
      (Real.fourierChar (-(xi * (2 : ℝ) ^ (-k)))).1 *
        (2 * Real.pi * Complex.I * (xi : ℂ) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi -
          ((2 : ℝ) ^ k : ℂ) * (xi : ℂ) *
            iteratedDeriv 1 (FourierTransform.fourier
              (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi) := by
  change FourierTransform.fourier
      (fun x : ℝ => (aux_sd_T (windowBasedBumpFunctions.phiFour b k) x : ℂ)) xi = _
  let Phi : SchwartzMap ℝ ℂ :=
    (phiFourSchwartz b k).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hPhi : (Phi : ℝ → ℂ) = fun x : ℝ =>
      (windowBasedBumpFunctions.phiFour b k x : ℂ) := by
    funext x
    simp [Phi, phiFourSchwartz_apply, SchwartzMap.postcompCLM_apply]
  have hreal : ContDiff ℝ 1 (windowBasedBumpFunctions.phiFour b k) := by
    have hfun : (fun x : ℝ => phiFourSchwartz b k x) =
        windowBasedBumpFunctions.phiFour b k := by
      funext x
      exact phiFourSchwartz_apply b k x
    rw [← hfun]
    exact (phiFourSchwartz b k).smooth 1
  have hT : (fun x : ℝ =>
      (aux_sd_T (windowBasedBumpFunctions.phiFour b k) x : ℂ)) =
      Auto.aux_T (fun x : ℝ => Phi x) := by
    rw [aux_TphiThree_aux_T_cast_eq _ hreal, hPhi]
  have hmain := Auto.fourierDerivativeMul Phi 0 xi
  rw [← hT, hPhi] at hmain
  simp only [Nat.cast_zero, zero_mul, zero_add, iteratedDeriv_zero,
    iteratedDeriv_one] at hmain
  let c : ℂ := ((2 : ℝ) ^ k : ℂ)
  let a : ℝ := (2 : ℝ) ^ (-k)
  let q : ℝ → ℂ := fun y => (Real.fourierChar (-(y * a))).1
  let H : ℝ → ℂ := FourierTransform.fourier
    (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))
  have hF : (fun y : ℝ => FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) y) =
      fun y => c * q y * H y := by
    funext y
    simpa [c, q, H, a] using phiFour_fourier_eq b k y
  have hlin : HasDerivAt (fun y : ℝ => -(y * a)) (-a) xi := by
    have hbase : HasDerivAt (fun y : ℝ => (-a) * y) (-a) xi := by
      exact hasDerivAt_const_mul (-a)
    convert hbase using 1
    ext y
    ring
  have hq0 : HasDerivAt q ((-a) •
      (2 * Real.pi * Complex.I * q xi)) xi := by
    simpa [q, Function.comp_def] using
      (Real.hasDerivAt_fourierChar (-(xi * a))).scomp xi hlin
  have hq : HasDerivAt q
      (-(2 * Real.pi * Complex.I * (a : ℂ) * q xi)) xi := by
    convert hq0 using 1; simp [Complex.real_smul]; ring
  let Theta : SchwartzMap ℝ ℂ :=
    (thetaTildeSchwartz b).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hTheta : (Theta : ℝ → ℂ) = fun x : ℝ =>
      (windowBasedBumpFunctions.thetaTilde b x : ℂ) := by
    funext x
    simp [Theta, thetaTildeSchwartz_apply, SchwartzMap.postcompCLM_apply]
  have hHs : ContDiff ℝ 1 H := by
    have hs : ContDiff ℝ 1 (FourierTransform.fourier Theta : ℝ → ℂ) :=
      (FourierTransform.fourier Theta).smooth 1
    dsimp [H]
    rw [← hTheta]
    simpa only [SchwartzMap.fourier_coe] using hs
  have hH : HasDerivAt H (iteratedDeriv 1 H xi) xi := by
    rw [iteratedDeriv_one]
    exact (hHs.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hprod : HasDerivAt (fun y => c * q y * H y)
      ((c * (-(2 * Real.pi * Complex.I * (a : ℂ) * q xi))) * H xi +
        (c * q xi) * iteratedDeriv 1 H xi) xi := by
    exact (hq.const_mul c).mul hH
  have hderiv : deriv (fun y : ℝ => FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) y) xi =
      (c * (-(2 * Real.pi * Complex.I * (a : ℂ) * q xi))) * H xi +
        (c * q xi) * iteratedDeriv 1 H xi := by
    rw [hF]
    exact hprod.deriv
  have hscale : c * (a : ℂ) = 1 := by
    dsimp [c, a]
    push_cast
    calc
      (2 : ℂ) ^ k * (2 : ℂ) ^ (-k) = (2 : ℂ) ^ (k + (-k)) :=
        (zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0) k (-k)).symm
      _ = 1 := by simp
  rw [hderiv] at hmain
  have halgebra :
      -((xi : ℂ) *
        (c * (-(2 * Real.pi * Complex.I * (a : ℂ) * q xi)) * H xi +
          c * q xi * iteratedDeriv 1 H xi)) =
        q xi * (2 * Real.pi * Complex.I * (xi : ℂ) * H xi -
          c * (xi : ℂ) * iteratedDeriv 1 H xi) := by
    calc
      -((xi : ℂ) *
          (c * (-(2 * Real.pi * Complex.I * (a : ℂ) * q xi)) * H xi +
            c * q xi * iteratedDeriv 1 H xi)) =
          (c * (a : ℂ)) * q xi *
            (2 * Real.pi * Complex.I * (xi : ℂ) * H xi) -
            q xi * (c * (xi : ℂ) * iteratedDeriv 1 H xi) := by ring
      _ = q xi * (2 * Real.pi * Complex.I * (xi : ℂ) * H xi -
          c * (xi : ℂ) * iteratedDeriv 1 H xi) := by rw [hscale]; ring
  exact hmain.trans (by simpa only [c, q, H, a] using halgebra)
end Auto
