-- Prove2me | Theorems.hex_2d.hex_06.Thm_Auto_aux_sum_range_sub_translate
-- name    : Auto.aux_sum_range_sub_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:52:50.72911+00:00
-- url     : https://prove2.me/theorems/2d067600-4665-5f15-b1eb-a65dfff6c816
-- title:
--   Auto: aux sum range sub translate
-- statement:
--   The Auto construction uses the aux sum range sub translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2600-L2609
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2600-L2609

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_sum_range_sub_translate {A : Type*} [AddCommGroup A]
    (f : ℤ → A) (a : ℤ) (N : ℕ) :
    (∑ r ∈ Finset.range N, (f (a + r) - f (a + r + 1))) =
      f a - f (a + N) := by sorry
