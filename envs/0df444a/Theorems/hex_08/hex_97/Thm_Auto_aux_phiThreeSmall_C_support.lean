-- Prove2me | Theorems.hex_08.hex_97.Thm_Auto_aux_phiThreeSmall_C_support
-- name    : Auto.aux_phiThreeSmall.C_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:03.553141+00:00
-- url     : https://prove2.me/theorems/08973440-0290-5e51-ae69-c7669cff7ec8
-- title:
--   aux phi Three Small: C support
-- statement:
--   The aux phi Three Small construction uses the C support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2929-L2931
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2929-L2931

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
open Auto.aux_phiThreeSmall
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeSmall.C_support (b : windowBasedBumpFunctions) :
    Function.support (C b) ⊆ aux_frequencyAnnulus := by sorry
