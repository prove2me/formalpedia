-- Prove2me | Theorems.hex_0d.hex_6d.Thm_Auto_aux_uniPairPhase_hasDerivAt
-- name    : Auto.aux_uniPairPhase_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:37:06.378763+00:00
-- url     : https://prove2.me/theorems/0d6d4074-229e-44f6-8fd4-50e0385061eb
-- title:
--   Auto: aux uni Pair Phase has Deriv At
-- statement:
--   The Auto construction uses the aux uni Pair Phase has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L625-L640
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L625-L640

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

theorem Auto.aux_uniPairPhase_hasDerivAt (x : ℝ) :
    HasDerivAt aux_uniPairPhase (aux_uniPairPhaseOne x) x := by sorry
