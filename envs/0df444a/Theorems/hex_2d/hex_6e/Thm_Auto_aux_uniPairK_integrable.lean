-- Prove2me | Theorems.hex_2d.hex_6e.Thm_Auto_aux_uniPairK_integrable
-- name    : Auto.aux_uniPairK_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:14.68031+00:00
-- url     : https://prove2.me/theorems/2d6ef8b6-c1aa-5aa3-be88-f8bd7d54f5e1
-- title:
--   Auto: aux uni Pair K integrable
-- statement:
--   The Auto construction uses the aux uni Pair K integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L306-L307
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L306-L307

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

theorem Auto.aux_uniPairK_integrable : Integrable aux_uniPairK := by sorry
