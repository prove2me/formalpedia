-- Prove2me | Theorems.hex_38.hex_0d.Thm_Auto_aux_leftBumpOneShortTwo_amplitude_deriv_zero_outside
-- name    : Auto.aux_leftBumpOneShortTwo_amplitude_deriv_zero_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:10:35.899684+00:00
-- url     : https://prove2.me/theorems/380d3541-73d9-5b82-b74e-e3cefe756010
-- title:
--   Auto: aux left Bump One Short Two amplitude deriv zero outside
-- statement:
--   The Auto construction uses the aux left Bump One Short Two amplitude deriv zero outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7222-L7236
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L7222-L7236

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOneShortTwo_amplitude_deriv_zero_outside (b : windowBasedBumpFunctions)
    (k : ℤ) (m : ℕ) (xi : ℝ) (hxi : xi ∉ aux_frequencyAnnulus) :
    iteratedDeriv m (aux_leftBumpOneShortTwo_amplitude b k) xi = 0 := by sorry
