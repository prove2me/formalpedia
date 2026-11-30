-- Prove2me | Theorems.hex_09.hex_86.Thm_Auto_aux_phiThree_icoC_moment
-- name    : Auto.aux_phiThree.icoC_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:15.770849+00:00
-- url     : https://prove2.me/theorems/0986b860-5801-4fec-a78d-ab9be4e5914d
-- title:
--   aux phi Three: ico C moment
-- statement:
--   The aux phi Three construction uses the ico C moment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2139-L2160
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2139-L2160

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

theorem Auto.aux_phiThree.icoC_moment (q : ℕ) :
    ∫ x : ℝ, |x| ^ q * ‖icoC x‖ = 1 / (q + 1 : ℝ) := by sorry
