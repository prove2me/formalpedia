-- Prove2me | Theorems.hex_2c.hex_5a.Thm_Auto_aux_thetaTilde_linearComplex_deriv_fun
-- name    : Auto.aux_thetaTilde_linearComplex_deriv_fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:58.739644+00:00
-- url     : https://prove2.me/theorems/2c5a8734-60bf-4fcd-a922-b4a359adf43a
-- title:
--   Auto: aux theta Tilde linear Complex deriv fun
-- statement:
--   The Auto construction uses the aux theta Tilde linear Complex deriv fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4889-L4893
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4889-L4893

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

theorem Auto.aux_thetaTilde_linearComplex_deriv_fun :
    deriv (fun y : ℝ => 2 * Real.pi * Complex.I * (y : ℂ)) =
      fun _ : ℝ => 2 * Real.pi * Complex.I := by sorry
