-- Prove2me | Theorems.hex_0f.hex_ee.Thm_Auto_aux_uniPair_partition
-- name    : Auto.aux_uniPair_partition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:39.935218+00:00
-- url     : https://prove2.me/theorems/0fee301f-9bc0-47ad-82a9-b2ebe807f30f
-- title:
--   Auto: aux uni Pair partition
-- statement:
--   The Auto construction uses the aux uni Pair partition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L601-L605
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L601-L605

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

theorem Auto.aux_uniPair_partition (x : ℝ) :
    aux_uniPairA x ^ 2 + (1 - aux_uniPairB x) ^ 2 = 1 := by sorry
