-- Prove2me | Theorems.hex_3a.hex_66.Thm_Auto_aux_char_indicator_mul_integrable
-- name    : Auto.aux_char_indicator_mul_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:10.166437+00:00
-- url     : https://prove2.me/theorems/3a66c9f7-274f-4975-b56f-18d46172c174
-- title:
--   Auto: aux char indicator mul integrable
-- statement:
--   The Auto construction uses the aux char indicator mul integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L466-L475
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L466-L475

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

theorem Auto.aux_char_indicator_mul_integrable (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    Integrable (fun y : ℝ => aux_indicator (Set.Icc 0 1) y * f (x - y)) := by sorry
