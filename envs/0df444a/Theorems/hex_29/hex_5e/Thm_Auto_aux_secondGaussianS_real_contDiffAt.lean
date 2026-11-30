-- Prove2me | Theorems.hex_29.hex_5e.Thm_Auto_aux_secondGaussianS_real_contDiffAt
-- name    : Auto.aux_secondGaussianS_real_contDiffAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:39.720157+00:00
-- url     : https://prove2.me/theorems/295e95df-2a67-5ef5-83f3-4591091b586a
-- title:
--   Auto: aux second Gaussian S real cont Diff At
-- statement:
--   For `Auto.secondGaussianEstimate`, the singular real factor
--    is smooth away from the
--   origin.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13026-L13049
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13026-L13049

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

theorem Auto.aux_secondGaussianS_real_contDiffAt (N : ℕ) (t nu x : ℝ)
    (ht : Real.sqrt 3 / 2 ≤ t) (hx : x ≠ 0) :
    ContDiffAt ℝ N (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu - 1) x := by sorry
