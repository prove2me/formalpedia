-- Prove2me | Theorems.hex_11.hex_f4.Thm_Auto_aux_smoothing_realRescaled_abs_bound
-- name    : Auto.aux_smoothing_realRescaled_abs_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:16.169962+00:00
-- url     : https://prove2.me/theorems/11f4e051-53ee-4e0b-8e48-fc3d5d142f63
-- title:
--   Auto: aux smoothing real Rescaled abs bound
-- statement:
--   The Auto construction uses the aux smoothing real Rescaled abs bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1586-L1594
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1586-L1594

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

theorem Auto.aux_smoothing_realRescaled_abs_bound (psi : ℝ → ℝ) (C t x : ℝ)
    (hC : ∀ y, |psi y| ≤ C) (ht : 0 < t) :
    ‖aux_realRescaled t psi x‖ ≤ C * t⁻¹ := by sorry
