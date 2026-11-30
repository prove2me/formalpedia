-- Prove2me | Theorems.hex_33.hex_d9.Thm_Auto_aux_shortLong_finset_log_integral_le
-- name    : Auto.aux_shortLong_finset_log_integral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:46.869375+00:00
-- url     : https://prove2.me/theorems/33d97699-36ee-5fcc-9d41-742b7b22969f
-- title:
--   Auto: aux short Long finset log integral le
-- statement:
--   The Auto construction uses the aux short Long finset log integral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1778-L1816
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1778-L1816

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

theorem Auto.aux_shortLong_finset_log_integral_le
    (κ : Finset ℤ) (g : ℤ → ℝ → ℝ≥0∞)
    (hg : ∀ k ∈ κ, AEMeasurable (g k) (volume.restrict (Set.Icc (1 : ℝ) 2)))
    (B : ℝ≥0∞)
    (hpoint : ∀ᵐ t ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
      ∑ k ∈ κ, g k t ≤ B) :
    (∑ k ∈ κ, ∫⁻ t in Set.Icc (1 : ℝ) 2,
      g k t * ENNReal.ofReal t⁻¹) ≤ B := by sorry
