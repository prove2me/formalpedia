-- Prove2me | Theorems.hex_36.hex_eb.Thm_Auto_aux_phiFour_TthetaTilde_integrable
-- name    : Auto.aux_phiFour_TthetaTilde_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:05:46.68515+00:00
-- url     : https://prove2.me/theorems/36eba5e4-1b02-44a8-9545-0929ad54245f
-- title:
--   Auto: aux phi Four Ttheta Tilde integrable
-- statement:
--   The Auto construction uses the aux phi Four Ttheta Tilde integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4449-L4453
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4449-L4453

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

theorem Auto.aux_phiFour_TthetaTilde_integrable (b : windowBasedBumpFunctions) :
    Integrable (aux_sd_T (windowBasedBumpFunctions.thetaTilde b)) := by sorry
