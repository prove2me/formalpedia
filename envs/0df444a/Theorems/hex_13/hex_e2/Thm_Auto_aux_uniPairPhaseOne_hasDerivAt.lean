-- Prove2me | Theorems.hex_13.hex_e2.Thm_Auto_aux_uniPairPhaseOne_hasDerivAt
-- name    : Auto.aux_uniPairPhaseOne_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:37:02.823357+00:00
-- url     : https://prove2.me/theorems/13e2cda9-6ed9-5b12-82e4-fae7818134a0
-- title:
--   Auto: aux uni Pair Phase One has Deriv At
-- statement:
--   The Auto construction uses the aux uni Pair Phase One has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L642-L651
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L642-L651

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

theorem Auto.aux_uniPairPhaseOne_hasDerivAt (x : ℝ) :
    HasDerivAt aux_uniPairPhaseOne (aux_uniPairPhaseTwo x) x := by sorry
