-- Prove2me | Theorems.hex_14.hex_24.Thm_Auto_aux_smoothing_indicator_Ico_eq_sub_Ici
-- name    : Auto.aux_smoothing_indicator_Ico_eq_sub_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:45.539333+00:00
-- url     : https://prove2.me/theorems/142410ac-7559-55d6-950f-2505717564aa
-- title:
--   Auto: aux smoothing indicator Ico eq sub Ici
-- statement:
--   The Auto construction uses the aux smoothing indicator Ico eq sub Ici property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1135-L1140
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1135-L1140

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

theorem Auto.aux_smoothing_indicator_Ico_eq_sub_Ici :
    aux_indicator (Set.Ico (0 : ℝ) 1) =
      fun x : ℝ => aux_indicator (Set.Ici 0) x - aux_indicator (Set.Ici 1) x := by sorry
