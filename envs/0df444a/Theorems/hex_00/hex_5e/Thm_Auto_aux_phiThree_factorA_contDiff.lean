-- Prove2me | Theorems.hex_00.hex_5e.Thm_Auto_aux_phiThree_factorA_contDiff
-- name    : Auto.aux_phiThree.factorA_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:52.779135+00:00
-- url     : https://prove2.me/theorems/005e2f5c-ef2f-5f6f-b185-324f98fcf4c2
-- title:
--   aux phi Three: factor A cont Diff
-- statement:
--   The aux phi Three construction uses the factor A cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2202-L2206
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2202-L2206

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
open Auto.aux_phiThree

theorem Auto.aux_phiThree.factorA_contDiff (k : ℤ) (q : ℕ) :
    ContDiff ℝ q (factorA k) := by sorry
