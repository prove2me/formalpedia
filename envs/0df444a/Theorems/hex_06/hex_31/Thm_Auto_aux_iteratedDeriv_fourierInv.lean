-- Prove2me | Theorems.hex_06.hex_31.Thm_Auto_aux_iteratedDeriv_fourierInv
-- name    : Auto.aux_iteratedDeriv_fourierInv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:18.460196+00:00
-- url     : https://prove2.me/theorems/06312d54-7259-5887-82eb-3e35d8d0836f
-- title:
--   Auto: aux iterated Deriv fourier Inv
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   identifies physical iterated derivatives with inverse Fourier transforms of polynomial
--   multipliers.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5474-L5506
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5474-L5506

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

theorem Auto.aux_iteratedDeriv_fourierInv (m : ℕ) (hat : ℝ → ℂ)
    (hmom : ∀ n : ℕ, n ≤ m → Integrable (fun xi : ℝ => xi ^ n • hat xi)) (x : ℝ) :
    iteratedDeriv m (FourierTransformInv.fourierInv hat) x =
      FourierTransformInv.fourierInv
        (fun xi : ℝ => (2 * Real.pi * Complex.I * (xi : ℂ)) ^ m * hat xi) x := by sorry
