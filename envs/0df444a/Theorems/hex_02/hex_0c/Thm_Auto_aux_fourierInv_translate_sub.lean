-- Prove2me | Theorems.hex_02.hex_0c.Thm_Auto_aux_fourierInv_translate_sub
-- name    : Auto.aux_fourierInv_translate_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:27.78926+00:00
-- url     : https://prove2.me/theorems/020c43a9-6269-4aca-a9d2-ba1bb14fb79e
-- title:
--   Auto: aux fourier Inv translate sub
-- statement:
--   For `Auto.meanValueBumpEstimate` and `meanValueBumpEstimate`,
--    this rewrites a
--   translated inverse Fourier transform as the inverse transform of its frequency-side difference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L70-L127
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L70-L127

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

theorem Auto.aux_fourierInv_translate_sub (f : ℝ → ℂ) (hf : Integrable f) (x y : ℝ) :
    FourierTransformInv.fourierInv f (x + y) - FourierTransformInv.fourierInv f x =
      FourierTransformInv.fourierInv
        (fun xi => f xi * ((𝐞 (xi * y) : ℂ) - 1)) x := by sorry
