-- Prove2me | Theorems.hex_27.hex_64.Thm_Auto_aux_smoothing_one_two_partial_sum
-- name    : Auto.aux_smoothing_one_two_partial_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:51.070717+00:00
-- url     : https://prove2.me/theorems/276457f9-bc53-423a-8b4c-7caa97b92b01
-- title:
--   Auto: aux smoothing one two partial sum
-- statement:
--   The Auto construction uses the aux smoothing one two partial sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1487-L1527
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1487-L1527

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_smoothing_one_two_partial_sum (b : windowBasedBumpFunctions)
    (N : ℕ) (hN : 1 ≤ N) :
    aux_integerIntervalSum
      (fun k ↦ fun y ↦ windowBasedBumpFunctions.phiOne b k y +
        windowBasedBumpFunctions.phiTwo b k y)
      (-(N : ℤ)) (-1) =
      aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (fun x ↦ aux_smoothing_R b (-(N : ℤ)) x - aux_smoothing_R b 0 x) := by sorry
