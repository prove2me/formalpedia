-- Prove2me | Theorems.hex_1b.hex_72.Thm_Auto_aux_smoothing_indicator_Ico_data
-- name    : Auto.aux_smoothing_indicator_Ico_data
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:59.897129+00:00
-- url     : https://prove2.me/theorems/1b726e5a-41a8-41e2-9c3a-240014673d79
-- title:
--   Auto: aux smoothing indicator Ico data
-- statement:
--   The Auto construction uses the aux smoothing indicator Ico data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1761-L1768
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1761-L1768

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

theorem Auto.aux_smoothing_indicator_Ico_data :
    Integrable (aux_indicator (Set.Ico (0 : ℝ) 1)) ∧
    Measurable (aux_indicator (Set.Ico (0 : ℝ) 1)) ∧
    (∀ x : ℝ, |aux_indicator (Set.Ico (0 : ℝ) 1) x| ≤ 1) := by sorry
