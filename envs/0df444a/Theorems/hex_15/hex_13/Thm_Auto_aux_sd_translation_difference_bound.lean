-- Prove2me | Theorems.hex_15.hex_13.Thm_Auto_aux_sd_translation_difference_bound
-- name    : Auto.aux_sd_translation_difference_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:37.822652+00:00
-- url     : https://prove2.me/theorems/15139dd7-a9fc-4858-b863-8ffb05903420
-- title:
--   Auto: aux sd translation difference bound
-- statement:
--   The Auto construction uses the aux sd translation difference bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L700-L714
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L700-L714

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

theorem Auto.aux_sd_translation_difference_bound
    (f : ℝ → ℝ) (hf : Integrable f) (p : ℝ) :
    (∫ x : ℝ, ‖f (x - p) - f x‖) ≤ 2 * ∫ x : ℝ, ‖f x‖ := by sorry
