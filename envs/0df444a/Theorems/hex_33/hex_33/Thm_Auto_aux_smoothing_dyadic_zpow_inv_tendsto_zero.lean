-- Prove2me | Theorems.hex_33.hex_33.Thm_Auto_aux_smoothing_dyadic_zpow_inv_tendsto_zero
-- name    : Auto.aux_smoothing_dyadic_zpow_inv_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:32.977726+00:00
-- url     : https://prove2.me/theorems/3333ac6a-a99d-4b90-a6cb-7d548334b87c
-- title:
--   Auto: aux smoothing dyadic zpow inv tendsto zero
-- statement:
--   The Auto construction uses the aux smoothing dyadic zpow inv tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1678-L1685
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1678-L1685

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

theorem Auto.aux_smoothing_dyadic_zpow_inv_tendsto_zero :
    Tendsto (fun N : ℕ => ((2 : ℝ) ^ (N : ℤ))⁻¹) atTop (nhds 0) := by sorry
