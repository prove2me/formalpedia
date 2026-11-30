-- Prove2me | Theorems.hex_1e.hex_a1.Thm_Auto_aux_uniPairA_compact
-- name    : Auto.aux_uniPairA_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:34.844983+00:00
-- url     : https://prove2.me/theorems/1ea1e5de-8d7e-4926-ba9f-5f3c15782a40
-- title:
--   Auto: aux uni Pair A compact
-- statement:
--   The Auto construction uses the aux uni Pair A compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L595-L596
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L595-L596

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

theorem Auto.aux_uniPairA_compact : HasCompactSupport aux_uniPairA := by sorry
