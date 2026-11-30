-- Prove2me | Theorems.hex_37.hex_2d.Thm_Auto_aux_thetaPrimitive_T_tilde_fourier_support
-- name    : Auto.aux_thetaPrimitive_T_tilde_fourier_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:22.933002+00:00
-- url     : https://prove2.me/theorems/372de496-5a23-5286-b3eb-fa21eb37db64
-- title:
--   Auto: aux theta Primitive T tilde fourier support
-- statement:
--   The Auto construction uses the aux theta Primitive T tilde fourier support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4183-L4224
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4183-L4224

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

theorem Auto.aux_thetaPrimitive_T_tilde_fourier_support (b : windowBasedBumpFunctions) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) x : ℂ))) ⊆
      aux_frequencyAnnulus := by sorry
