-- Prove2me | Theorems.hex_16.hex_d8.Thm_Auto_aux_uniPair_convolution_abs_le_of_bound
-- name    : Auto.aux_uniPair_convolution_abs_le_of_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:10.532043+00:00
-- url     : https://prove2.me/theorems/16d83c3d-e236-4148-b35d-e38d913e6434
-- title:
--   Auto: aux uni Pair convolution abs le of bound
-- statement:
--   The Auto construction uses the aux uni Pair convolution abs le of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L434-L459
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L434-L459

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_uniPair_convolution_abs_le_of_bound (f k : ℝ → ℝ) (C x : ℝ)
    (hf : Integrable f) (hk : Integrable k)
    (hk_nonneg : ∀ t, 0 ≤ k t) (hk_mass : ∫ t : ℝ, k t = 1)
    (hbound : ∀ t, |f t| ≤ C) :
    |(f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x| ≤ C := by sorry
