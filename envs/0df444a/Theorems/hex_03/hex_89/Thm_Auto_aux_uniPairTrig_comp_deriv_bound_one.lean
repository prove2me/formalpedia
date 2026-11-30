-- Prove2me | Theorems.hex_03.hex_89.Thm_Auto_aux_uniPairTrig_comp_deriv_bound_one
-- name    : Auto.aux_uniPairTrig.comp_deriv_bound_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:47.075108+00:00
-- url     : https://prove2.me/theorems/03893db0-53b0-4c5f-8d02-0b5beceebbaf
-- title:
--   aux uni Pair Trig: comp deriv bound one
-- statement:
--   The aux uni Pair Trig construction uses the comp deriv bound one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L747-L760
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L747-L760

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
open Auto.aux_uniPairTrig

theorem Auto.aux_uniPairTrig.comp_deriv_bound_one (g H : ℝ → ℝ)
    (hg : Differentiable ℝ g) (hH : ContDiff ℝ 1 H)
    (hg1 : ∀ x, ‖deriv g x‖ ≤ 1)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8) (x : ℝ) :
    ‖iteratedDeriv 1 (g ∘ u H) x‖ ≤ 64 / 5 := by sorry
