-- Prove2me | Theorems.hex_01.hex_d2.Thm_Auto_aux_iteratedDeriv_fourierPhase_sub_one
-- name    : Auto.aux_iteratedDeriv_fourierPhase_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:46:14.553343+00:00
-- url     : https://prove2.me/theorems/01d2f976-327b-584f-a567-4a74c5e480d3
-- title:
--   Auto: aux iterated Deriv fourier Phase sub one
-- statement:
--   For `Auto.meanValueBumpEstimate`, this separates the zeroth
--    derivative of the phase
--   difference from its positive-order derivatives for `meanValueBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4864-L4882
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4864-L4882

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

theorem Auto.aux_iteratedDeriv_fourierPhase_sub_one (n : ℕ) (y t : ℝ) :
    iteratedDeriv n (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) t =
      if n = 0 then (Real.fourierChar (t * y)).1 - 1 else
        (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ n *
          (Real.fourierChar (t * y)).1 := by sorry
