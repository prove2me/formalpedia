-- Prove2me | Theorems.hex_46.hex_64.Thm_Auto_phiFour_fourier_eq
-- name    : Auto.phiFour_fourier_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:41.87335+00:00
-- url     : https://prove2.me/theorems/4664cd03-2bba-5ff9-b70b-4beed37dccba
-- title:
--   Auto: phi Four fourier eq
-- statement:
--   The Fourier transform of `phiFour`, with its translation phase explicit.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4494-L4525
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4494-L4525

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.phiFour_fourier_eq (b : windowBasedBumpFunctions) (k : ℤ)
    (xi : ℝ) :
    FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.phiFour b k x : ℂ)) xi =
      ((2 : ℝ) ^ k : ℂ) *
        Real.fourierChar (-(xi * (2 : ℝ) ^ (-k))) *
          FourierTransform.fourier
            (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) xi := by sorry
