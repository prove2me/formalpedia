-- Prove2me | Theorems.hex_2b.hex_f6.Thm_Auto_aux_uniPairProfile_deriv_bound
-- name    : Auto.aux_uniPairProfile_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:05:29.360701+00:00
-- url     : https://prove2.me/theorems/2bf631ef-fcf3-5bdc-946b-a898b783d4b9
-- title:
--   Auto: aux uni Pair Profile deriv bound
-- statement:
--   The Auto construction uses the aux uni Pair Profile deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L461-L480
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L461-L480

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

theorem Auto.aux_uniPairProfile_deriv_bound (m : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3)
    (x : ℝ) :
    ‖iteratedDeriv m aux_uniPairProfile x‖ ≤
      if m = 1 then 8 else if m = 2 then 128 else 4096 := by sorry
