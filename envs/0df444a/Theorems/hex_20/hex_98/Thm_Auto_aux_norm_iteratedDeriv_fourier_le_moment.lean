-- Prove2me | Theorems.hex_20.hex_98.Thm_Auto_aux_norm_iteratedDeriv_fourier_le_moment
-- name    : Auto.aux_norm_iteratedDeriv_fourier_le_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:48:44.855843+00:00
-- url     : https://prove2.me/theorems/20984cf6-0312-5320-853d-e5140f95d4d9
-- title:
--   Auto: aux norm iterated Deriv fourier le moment
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   transfers absolute polynomial moments of a function to explicit pointwise bounds for the
--   corresponding derivatives of its Fourier transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3258-L3298
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3258-L3298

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

theorem Auto.aux_norm_iteratedDeriv_fourier_le_moment (f : ℝ → ℂ) (n : ℕ)
    (hfmeas : AEStronglyMeasurable f volume)
    (hmom : ∀ j : ℕ, j ≤ n → Integrable (fun x : ℝ => |x| ^ j * ‖f x‖)) (xi : ℝ) :
    ‖iteratedDeriv n (FourierTransform.fourier f) xi‖ ≤
      (2 * Real.pi) ^ n * ∫ x : ℝ, |x| ^ n * ‖f x‖ := by sorry
