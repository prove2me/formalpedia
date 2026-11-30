-- Prove2me | Theorems.hex_1c.hex_af.Thm_Auto_aux_phiThree_icoC_measurable
-- name    : Auto.aux_phiThree.icoC_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:56.234455+00:00
-- url     : https://prove2.me/theorems/1cafd8b9-72f3-5c08-9f85-3319e76941c1
-- title:
--   aux phi Three: ico C measurable
-- statement:
--   The aux phi Three construction uses the ico C measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2121-L2126
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2121-L2126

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

theorem Auto.aux_phiThree.icoC_measurable : Measurable icoC := by sorry
