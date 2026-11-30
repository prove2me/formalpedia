-- Prove2me | Theorems.hex_11.hex_df.Thm_Auto_aux_norm_fourier_sub_le_integral
-- name    : Auto.aux_norm_fourier_sub_le_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:15.279159+00:00
-- url     : https://prove2.me/theorems/11df55ff-aef1-4568-8580-baf8963ea8fd
-- title:
--   Auto: aux norm fourier sub le integral
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this is the $L^1$ Lipschitz bound for the Fourier
--   transform at a fixed frequency.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2891-L2913
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2891-L2913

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

theorem Auto.aux_norm_fourier_sub_le_integral (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    ‖𝓕 (fun x : ℝ => (f x : ℂ)) xi - 𝓕 (fun x : ℝ => (g x : ℂ)) xi‖ ≤
      ∫ x : ℝ, |f x - g x| := by sorry
