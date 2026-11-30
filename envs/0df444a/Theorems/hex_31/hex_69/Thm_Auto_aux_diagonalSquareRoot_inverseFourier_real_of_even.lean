-- Prove2me | Theorems.hex_31.hex_69.Thm_Auto_aux_diagonalSquareRoot_inverseFourier_real_of_even
-- name    : Auto.aux_diagonalSquareRoot_inverseFourier_real_of_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:56:51.375291+00:00
-- url     : https://prove2.me/theorems/31692100-b7e0-5b5b-bfbb-ab1d10ed7d08
-- title:
--   Auto: aux diagonal Square Root inverse Fourier real of even
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this proves that inverse Fourier transforms of integrable even real
--   profiles have zero imaginary part.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7865-L7898
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7865-L7898

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_diagonalSquareRoot_inverseFourier_real_of_even (f : ℝ → ℝ) (hf : Integrable f)
    (heven : ∀ ξ : ℝ, f (-ξ) = f ξ) (x : ℝ) :
    (FourierTransformInv.fourierInv (fun ξ : ℝ => (f ξ : ℂ)) x).im = 0 := by sorry
