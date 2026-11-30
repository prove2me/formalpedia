-- Prove2me | Theorems.hex_40.hex_5c.Thm_Auto_aux_fourierProfile_decay_zero
-- name    : Auto.aux_fourierProfile_decay_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:49:20.301742+00:00
-- url     : https://prove2.me/theorems/405cd0da-3ac8-586a-bc24-8326457f7e8b
-- title:
--   Auto: aux fourier Profile decay zero
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   is the zero-order compact-support bound needed to complement the positive-order inverse-Fourier
--   decay argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5514-L5547
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5514-L5547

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

theorem Auto.aux_fourierProfile_decay_zero (g : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hsupp : tsupport g ⊆ Set.Icc (-1 : ℝ) 1)
    (hprofile : ∀ xi : ℝ, ‖g xi‖ ≤ B) (x : ℝ) :
    ‖FourierTransformInv.fourierInv g x‖ ≤
      (2 : ℝ) ^ (0 + 2) * B * bracketBump x ^ (0 : ℕ) := by sorry
