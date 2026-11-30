-- Prove2me | Theorems.hex_26.hex_ba.Thm_Auto_aux_smoothing_phiZero_partial_sum
-- name    : Auto.aux_smoothing_phiZero_partial_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:36.02122+00:00
-- url     : https://prove2.me/theorems/26ba4190-1305-54a0-871a-c4aa3877cd9f
-- title:
--   Auto: aux smoothing phi Zero partial sum
-- statement:
--   The Auto construction uses the aux smoothing phi Zero partial sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1371-L1409
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1371-L1409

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

theorem Auto.aux_smoothing_phiZero_partial_sum (b : windowBasedBumpFunctions) (N : ℕ) :
    aux_integerIntervalSum (windowBasedBumpFunctions.phiZero b) (-2) (N : ℤ) =
      aux_realConvolution (aux_smoothing_G b)
        (fun x ↦ aux_smoothing_R b (-2) x - aux_smoothing_R b ((N : ℤ) + 1) x) := by sorry
