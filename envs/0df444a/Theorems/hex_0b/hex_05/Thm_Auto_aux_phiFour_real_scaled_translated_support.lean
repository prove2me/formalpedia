-- Prove2me | Theorems.hex_0b.hex_05.Thm_Auto_aux_phiFour_real_scaled_translated_support
-- name    : Auto.aux_phiFour_real_scaled_translated_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:05:29.627377+00:00
-- url     : https://prove2.me/theorems/0b0588d6-ae29-4292-b5a4-23ba372f2f0a
-- title:
--   Auto: aux phi Four real scaled translated support
-- statement:
--   The Auto construction uses the aux phi Four real scaled translated support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4393-L4412
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4393-L4412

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

theorem Auto.aux_phiFour_real_scaled_translated_support
    (c a : ℝ) (f : ℝ → ℝ) (s : Set ℝ)
    (hs : Function.support
      (FourierTransform.fourier (fun x : ℝ => (f x : ℂ))) ⊆ s) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => ((c * f (x - a) : ℝ) : ℂ))) ⊆ s := by sorry
