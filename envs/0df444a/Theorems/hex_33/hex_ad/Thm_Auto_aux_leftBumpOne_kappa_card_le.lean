-- Prove2me | Theorems.hex_33.hex_ad.Thm_Auto_aux_leftBumpOne_kappa_card_le
-- name    : Auto.aux_leftBumpOne_kappa_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:47.765351+00:00
-- url     : https://prove2.me/theorems/33ad306a-b1bd-4789-9cb5-7331a8e0312b
-- title:
--   Auto: aux left Bump One kappa card le
-- statement:
--   The Auto construction uses the aux left Bump One kappa card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10246-L10260
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10246-L10260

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

theorem Auto.aux_leftBumpOne_kappa_card_le {J : ℕ}
    (t : Fin (J + 1) → ℝ) (_htpos : ∀ j, 0 < t j)
    (kappa : Finset ℤ)
    (hkappa : ∀ k, k ∈ kappa ↔ ∃ j,
      (2 : ℝ) ^ k ≤ t j ∧ t j < (2 : ℝ) ^ (k + 1)) :
    kappa.card ≤ J + 1 := by sorry
