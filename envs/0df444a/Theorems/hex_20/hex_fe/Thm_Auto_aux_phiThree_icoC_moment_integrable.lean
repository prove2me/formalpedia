-- Prove2me | Theorems.hex_20.hex_fe.Thm_Auto_aux_phiThree_icoC_moment_integrable
-- name    : Auto.aux_phiThree.icoC_moment_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:03:12.889456+00:00
-- url     : https://prove2.me/theorems/20fef8ae-bea6-5b36-938f-96bcbeb7c50a
-- title:
--   aux phi Three: ico C moment integrable
-- statement:
--   The aux phi Three construction uses the ico C moment integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2128-L2137
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2128-L2137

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

theorem Auto.aux_phiThree.icoC_moment_integrable (q : ℕ) :
    Integrable (fun x : ℝ => x ^ q • icoC x) := by sorry
