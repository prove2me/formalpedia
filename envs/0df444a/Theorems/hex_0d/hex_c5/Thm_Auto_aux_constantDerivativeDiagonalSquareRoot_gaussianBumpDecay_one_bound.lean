-- Prove2me | Theorems.hex_0d.hex_c5.Thm_Auto_aux_constantDerivativeDiagonalSquareRoot_gaussianBumpDecay_one_bound
-- name    : Auto.aux_constantDerivativeDiagonalSquareRoot_gaussianBumpDecay_one_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:56:13.96859+00:00
-- url     : https://prove2.me/theorems/0dc5921c-0c1f-5610-acc2-0e1e8f581090
-- title:
--   Auto: aux constant Derivative Diagonal Square Root gaussian Bump Decay one bound
-- statement:
--   For `constantDerivativeDiagonalSquareRoot`, this is the corresponding
--   first-order Gaussian constant estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9839-L9860
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9839-L9860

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

theorem Auto.aux_constantDerivativeDiagonalSquareRoot_gaussianBumpDecay_one_bound (N : ℕ) :
    C_gaussianBumpDecay 1 N ≤ (2 : ℝ) ^ ((N + 1) ^ 2 + 4) := by sorry
