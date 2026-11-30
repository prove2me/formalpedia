-- Prove2me | Theorems.hex_27.hex_1b.Thm_Auto_aux_leftBumpOne_finset_sqrt_mul_sqrt_le
-- name    : Auto.aux_leftBumpOne_finset_sqrt_mul_sqrt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:40.192328+00:00
-- url     : https://prove2.me/theorems/271ba9f9-26f0-497c-9de8-46121e0bd043
-- title:
--   Auto: aux left Bump One finset sqrt mul sqrt le
-- statement:
--   The Auto construction uses the aux left Bump One finset sqrt mul sqrt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10212-L10226
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10212-L10226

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

theorem Auto.aux_leftBumpOne_finset_sqrt_mul_sqrt_le {ι : Type*} (κ : Finset ι)
    (p q : ι → ℝ≥0∞) :
    (∑ i ∈ κ, p i ^ ((2 : ℝ)⁻¹) * q i ^ ((2 : ℝ)⁻¹)) ≤
      (∑ i ∈ κ, p i) ^ ((2 : ℝ)⁻¹) *
        (∑ i ∈ κ, q i) ^ ((2 : ℝ)⁻¹) := by sorry
