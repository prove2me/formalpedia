-- Prove2me | solution 2 for Auto.aux_leftBumpOne_dyadic_index_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:32.372957+00:00
-- url     : https://prove2.me/submissions/4010da74-ad96-4974-9da9-7b0afce38499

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
namespace Auto
theorem _root_.solution {x : ℝ} {k l : ℤ}
    (hk : (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1))
    (hl : (2 : ℝ) ^ l ≤ x ∧ x < (2 : ℝ) ^ (l + 1)) :
    k = l := by
  apply le_antisymm
  · by_contra hnot
    have hlt : l < k := lt_of_not_ge hnot
    have hstep : l + 1 ≤ k := Int.add_one_le_iff.mpr hlt
    have hp : (2 : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ k :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hstep
    exact (not_lt_of_ge (hp.trans hk.1)) hl.2
  · by_contra hnot
    have hlt : k < l := lt_of_not_ge hnot
    have hstep : k + 1 ≤ l := Int.add_one_le_iff.mpr hlt
    have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ l :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hstep
    exact (not_lt_of_ge (hp.trans hl.1)) hk.2
end Auto
