-- Prove2me | Theorems.hex_29.hex_d6.Thm_Auto_aux_gaussianBumpDecomposition_inverseFourier_add
-- name    : Auto.aux_gaussianBumpDecomposition_inverseFourier_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:37.80481+00:00
-- url     : https://prove2.me/theorems/29d64451-5a7a-5e8d-b12b-2f9811e51a49
-- title:
--   Auto: aux gaussian Bump Decomposition inverse Fourier add
-- statement:
--   Auxiliary for gaussianBumpDecomposition: inverse Fourier transform preserves addition
--   for integrable functions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14681-L14701
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14681-L14701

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

theorem Auto.aux_gaussianBumpDecomposition_inverseFourier_add (f g : ℝ → ℂ) (hf : Integrable f)
    (hg : Integrable g) :
    FourierTransformInv.fourierInv (f + g) =
      FourierTransformInv.fourierInv f + FourierTransformInv.fourierInv g := by sorry
