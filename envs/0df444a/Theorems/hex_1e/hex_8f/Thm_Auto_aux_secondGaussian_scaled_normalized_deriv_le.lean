-- Prove2me | Theorems.hex_1e.hex_8f.Thm_Auto_aux_secondGaussian_scaled_normalized_deriv_le
-- name    : Auto.aux_secondGaussian_scaled_normalized_deriv_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:13.20828+00:00
-- url     : https://prove2.me/theorems/1e8f071a-1809-43ac-9b1c-08cf0657ad5a
-- title:
--   Auto: aux second Gaussian scaled normalized deriv le
-- statement:
--   For `Auto.secondGaussianEstimate`, scaling an argument by a
--    factor in `[0,1]`
--   does not enlarge the Fourier-normalized derivative norm.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12876-L12890
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12876-L12890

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

theorem Auto.aux_secondGaussian_scaled_normalized_deriv_le (n : ℕ) (lambda : ℝ) (F : ℝ → ℂ) (x : ℝ)
    (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1) (hF : ContDiff ℝ n F) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ n * ‖iteratedDeriv n (fun z : ℝ => F (lambda * z)) x‖ ≤
      ((2 * Real.pi)⁻¹ : ℝ) ^ n * ‖iteratedDeriv n F (lambda * x)‖ := by sorry
