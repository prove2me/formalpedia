-- Prove2me | Theorems.hex_20.hex_9b.Thm_Auto_aux_smoothing_convolution_Ici_sub_eq_Ico
-- name    : Auto.aux_smoothing_convolution_Ici_sub_eq_Ico
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:57.505593+00:00
-- url     : https://prove2.me/theorems/209ba3f4-a1fe-579a-ac8b-1283a91bebea
-- title:
--   Auto: aux smoothing convolution Ici sub eq Ico
-- statement:
--   The Auto construction uses the aux smoothing convolution Ici sub eq Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1142-L1168
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1142-L1168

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

theorem Auto.aux_smoothing_convolution_Ici_sub_eq_Ico (g : ℝ → ℝ) (hg : Integrable g) :
    aux_realConvolution (aux_indicator (Set.Ici 0)) g +
        (-aux_realConvolution (aux_indicator (Set.Ici 1)) g) =
      aux_realConvolution (aux_indicator (Set.Ico 0 1)) g := by sorry
