-- Prove2me | Theorems.hex_0f.hex_d4.Thm_Auto_aux_standardBumpConvolution_eq_one_on
-- name    : Auto.aux_standardBumpConvolution_eq_one_on
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:13.977358+00:00
-- url     : https://prove2.me/theorems/0fd436a2-c95c-4c3d-97f7-bc7d24a084ab
-- title:
--   Auto: aux standard Bump Convolution eq one on
-- statement:
--   For `Auto.standardBumpProperties`, convolving with a supported
--    probability density preserves
--   a plateau after shrinking it by the support radius.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1223-L1241
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1223-L1241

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

theorem Auto.aux_standardBumpConvolution_eq_one_on (f u : ℝ → ℝ) (a b r x : ℝ)
    (huSupp : Function.support u ⊆ Set.Icc (-r) r)
    (huMass : ∫ t : ℝ, u t = 1)
    (hfOne : ∀ z ∈ Set.Icc a b, f z = 1)
    (hx : x ∈ Set.Icc (a + r) (b - r)) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x = 1 := by sorry
