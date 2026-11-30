-- Prove2me | Theorems.hex_3b.hex_d8.Thm_Auto_aux_phiThreeBC_F_contDiff
-- name    : Auto.aux_phiThreeBC.F_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:21.913605+00:00
-- url     : https://prove2.me/theorems/3bd8dbdf-07de-5fe7-8e07-6c9dd66b5f77
-- title:
--   aux phi Three BC: F cont Diff
-- statement:
--   The aux phi Three BC construction uses the F cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2383-L2392
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2383-L2392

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
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeBC.F_contDiff (b : windowBasedBumpFunctions) : ContDiff ℝ 3 (F b) := by sorry
