-- Prove2me | Theorems.hex_35.hex_2f.Thm_Auto_aux_char_convolution_sub_right
-- name    : Auto.aux_char_convolution_sub_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:13.502702+00:00
-- url     : https://prove2.me/theorems/352f5cf6-074a-5878-a465-3c4f009f1d65
-- title:
--   Auto: aux char convolution sub right
-- statement:
--   The Auto construction uses the aux char convolution sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L515-L528
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L515-L528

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

theorem Auto.aux_char_convolution_sub_right (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    aux_realConvolution (aux_indicator (Set.Icc 0 1)) (fun x ↦ f x - g x) =
      fun x ↦ aux_realConvolution (aux_indicator (Set.Icc 0 1)) f x -
        aux_realConvolution (aux_indicator (Set.Icc 0 1)) g x := by sorry
