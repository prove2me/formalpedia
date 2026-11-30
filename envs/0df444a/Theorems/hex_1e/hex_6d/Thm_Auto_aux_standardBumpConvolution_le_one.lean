-- Prove2me | Theorems.hex_1e.hex_6d.Thm_Auto_aux_standardBumpConvolution_le_one
-- name    : Auto.aux_standardBumpConvolution_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:37.197757+00:00
-- url     : https://prove2.me/theorems/1e6d4c39-d4a4-5ada-b536-265090d9107e
-- title:
--   Auto: aux standard Bump Convolution le one
-- statement:
--   For `Auto.standardBumpProperties`, convolution with a
--    probability density preserves the
--   upper bound one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1189-L1204
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1189-L1204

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

theorem Auto.aux_standardBumpConvolution_le_one (f g : ℝ → ℝ)
    (hfInt : Integrable f) (hgInt : Integrable g)
    (hfnonneg : ∀ x, 0 ≤ f x) (hfle : ∀ x, f x ≤ 1)
    (hgnonneg : ∀ x, 0 ≤ g x) (hgint : ∫ x : ℝ, g x = 1) (x : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x ≤ 1 := by sorry
