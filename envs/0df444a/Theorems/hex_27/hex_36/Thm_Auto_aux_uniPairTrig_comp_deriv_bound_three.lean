-- Prove2me | Theorems.hex_27.hex_36.Thm_Auto_aux_uniPairTrig_comp_deriv_bound_three
-- name    : Auto.aux_uniPairTrig.comp_deriv_bound_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:26.98323+00:00
-- url     : https://prove2.me/theorems/273658ed-597d-552d-9977-87af9fdb9f45
-- title:
--   aux uni Pair Trig: comp deriv bound three
-- statement:
--   The aux uni Pair Trig construction uses the comp deriv bound three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L803-L872
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L803-L872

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

theorem Auto.aux_uniPairTrig.comp_deriv_bound_three (g H : ℝ → ℝ)
    (hg : ContDiff ℝ 3 g) (hH : ContDiff ℝ 3 H)
    (hg3 : ∀ q : ℕ, q ≤ 3 → ∀ x, ‖iteratedDeriv q g x‖ ≤ 1)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8)
    (hH2 : ∀ x, ‖iteratedDeriv 2 H x‖ ≤ 128)
    (hH3 : ∀ x, ‖iteratedDeriv 3 H x‖ ≤ 4096) (x : ℝ) :
    ‖iteratedDeriv 3 (g ∘ u H) x‖ ≤ 2064384 / 125 := by sorry
