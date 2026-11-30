-- Prove2me | Theorems.hex_0d.hex_e7.Thm_Auto_aux_char_realRescaled_continuous
-- name    : Auto.aux_char_realRescaled_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:50.485678+00:00
-- url     : https://prove2.me/theorems/0de74254-d1f6-5215-a908-4b55c1214e4e
-- title:
--   Auto: aux char real Rescaled continuous
-- statement:
--   The Auto construction uses the aux char real Rescaled continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L460-L464
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L460-L464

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

theorem Auto.aux_char_realRescaled_continuous (t : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (aux_realRescaled t f) := by sorry
