-- Prove2me | Theorems.hex_0d.hex_fb.Thm_Auto_aux_smoothing_rescaled_theta_integrable
-- name    : Auto.aux_smoothing_rescaled_theta_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:16.171334+00:00
-- url     : https://prove2.me/theorems/0dfbf035-2064-46b8-a7f6-dee6d83a759b
-- title:
--   Auto: aux smoothing rescaled theta integrable
-- statement:
--   The Auto construction uses the aux smoothing rescaled theta integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1309-L1318
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1309-L1318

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

theorem Auto.aux_smoothing_rescaled_theta_integrable
    (b : windowBasedBumpFunctions) (ell : ℤ) :
    Integrable (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b)) := by sorry
