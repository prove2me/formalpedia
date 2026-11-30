-- Prove2me | Theorems.hex_47.hex_78.Thm_Auto_aux_thetaTilde_linearComplex_mul_norm_ge_one
-- name    : Auto.aux_thetaTilde_linearComplex_mul_norm_ge_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:05:52.096736+00:00
-- url     : https://prove2.me/theorems/477821f8-ad19-5f36-840e-6c6a201bc94c
-- title:
--   Auto: aux theta Tilde linear Complex mul norm ge one
-- statement:
--   The Auto construction uses the aux theta Tilde linear Complex mul norm ge one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4922-L4928
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4922-L4928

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

theorem Auto.aux_thetaTilde_linearComplex_mul_norm_ge_one {xi : ℝ}
    (hxi : xi ∈ aux_frequencyAnnulus) :
    1 ≤ ‖2 * Real.pi * Complex.I * (xi : ℂ)‖ := by sorry
